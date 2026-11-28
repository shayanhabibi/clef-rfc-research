From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From Clef Require Import RFC0004.Language RFC0004.Inference.
Open Scope Z_scope.

(**md # Paths

After a branch the compiler holds two sets of facts, one from each arm, and must decide what to keep
where the arms meet. This module weighs three answers by the compiler storage each takes and the
facts each keeps.

- **One environment per path.** Exact, and its storage doubles with every branch.
- **An interval per variable.** Two integers per variable whatever the number of branches. It loses
  facts that hold on every path, and a lost fact can surface downstream as a run-time check the
  compiler could have erased, or as a program it rejects.
- **A disjunction of the environments.** Exact for the facts kept, and its size grows with the
  number of paths, like the first.

The chain of branches is the one of [Inference](Clef.RFC0004.Inference.html), whose inferred
requirement grows in the same way.
*)

(**md ## Path environments *)

(** The branch conditions along each path through a statement, one list per path. A branch splits
    every path, and a sequence pairs each path of the first statement with each of the second. A
    loop is summarised by its invariant and a call by its contract, so each adds one path.
    - [c:] the statement. *)
Fixpoint paths (c : stmt) : list (list bexp) :=
  match c with
  | SSeq c1 c2 => flat_map (fun p => map (fun q => p ++ q) (paths c2)) (paths c1)
  | SIf b c1 c2 => map (cons b) (paths c1) ++ map (cons (BNot b)) (paths c2)
  | _ => [[]]
  end.

Lemma length_paths_seq (L1 L2 : list (list bexp)) :
  length (flat_map (fun p => map (fun q => p ++ q) L2) L1) = (length L1 * length L2)%nat.
Proof.
  induction L1 as [| p L1 IH]; simpl; [reflexivity |].
  rewrite length_app, length_map, IH. reflexivity.
Qed.

(**md
**A path-exact analysis stores `2^k` environments after `k` branches.**

The number of paths doubles at each branch of the chain, so an analysis that keeps the facts of
each path separately stores one environment for each of the `2^k` paths. The environments are all
different, as `paths_distinct` shows, so storing equal ones once does not help: the growth is in
the information kept, not in its representation.
*)
Theorem path_environments_double (k : nat) : length (paths (chain k)) = (2 ^ k)%nat.
Proof.
  induction k as [| k IH]; [reflexivity |].
  change (paths (chain (S k))) with
    (flat_map (fun p => map (fun q => p ++ q) (paths (chain k))) (paths branch)).
  rewrite length_paths_seq, IH. simpl. lia.
Qed.

Lemma NoDup_map_prefix (h : bexp) (L : list (list bexp)) :
  NoDup L -> NoDup (map (fun q => [h] ++ q) L).
Proof.
  intros H. induction H as [| q L Hq _ IH]; simpl; constructor; [| exact IH].
  intros Hin. apply in_map_iff in Hin as [q' [E Hq']]. injection E as E. subst q'.
  contradiction.
Qed.

(** The paths of the chain are pairwise different. *)
Lemma paths_distinct (k : nat) : NoDup (paths (chain k)).
Proof.
  induction k as [| k IH]; [constructor; [intros [] | constructor] |].
  change (paths (chain (S k))) with
    (flat_map (fun p => map (fun q => p ++ q) (paths (chain k))) (paths branch)).
  simpl. rewrite app_nil_r.
  apply NoDup_app; [apply NoDup_map_prefix, IH | apply NoDup_map_prefix, IH |].
  intros p Hp1 Hp2. apply in_map_iff in Hp1 as [q1 [E1 _]].
  apply in_map_iff in Hp2 as [q2 [E2 _]]. subst p. simpl in E2. injection E2 as E2 _.
  discriminate E2.
Qed.

(**md ## Intervals

An interval keeps, for one variable, a least and a greatest value. It is two integers.
*)

(** An interval of integers, from [lo] to [hi]. *)
Record interval : Type := Itv { lo : Z; hi : Z }.

(** A value lies in an interval. *)
Definition in_itv (v : Z) (i : interval) : Prop := lo i <= v <= hi i.

(** The join of two intervals: the least interval that holds both.
    - [i:] the interval from one arm.
    - [j:] the interval from the other. *)
Definition hull (i j : interval) : interval := Itv (Z.min (lo i) (lo j)) (Z.max (hi i) (hi j)).

(**md
**The hull of two intervals is sound.**

A value that lies in the interval of either arm lies in the hull. Every fact the hull gives after
the join is therefore true on whichever path was taken.
*)
Theorem hull_is_sound (i j : interval) (v : Z) :
  in_itv v i \/ in_itv v j -> in_itv v (hull i j).
Proof.
  unfold in_itv, hull. simpl. intros [H | H]; lia.
Qed.

(**md
**The hull is the least interval that holds both arms.**

Any interval that holds every value of two non-empty intervals contains their hull. The facts the
hull loses are lost by any join into a single interval, so the loss is the price of the
representation, not of a poor choice of join.

- [k:] any interval that holds both.
*)
Theorem hull_is_least (i j k : interval) :
  lo i <= hi i -> lo j <= hi j ->
  (forall v, in_itv v i \/ in_itv v j -> in_itv v k) ->
  lo k <= lo (hull i j) /\ hi (hull i j) <= hi k.
Proof.
  unfold in_itv, hull. simpl. intros Hi Hj H.
  pose proof (H (lo i) (or_introl (conj (Z.le_refl _) Hi))).
  pose proof (H (lo j) (or_intror (conj (Z.le_refl _) Hj))).
  pose proof (H (hi i) (or_introl (conj Hi (Z.le_refl _)))).
  pose proof (H (hi j) (or_intror (conj Hj (Z.le_refl _)))).
  lia.
Qed.

(** The rule a range analysis applies to an obligation `n < x`: it holds when [n] is below the
    least value of `x`.
    - [n:] the constant bound.
    - [i:] the interval of `x`. *)
Definition lt_rule (n : Z) (i : interval) : bool := n <? lo i.

Lemma lt_rule_sound (n : Z) (i : interval) (v : Z) : lt_rule n i = true -> in_itv v i -> n < v.
Proof. unfold lt_rule, in_itv. intros H Hv. apply Z.ltb_lt in H. lia. Qed.

(**md ## The hull at work

```fsharp
let size = if c then 10 else 20
let x = a[9]        // needs 9 < size
// size <> 15 is true here as well
```

On the first path `size` is 10 and on the second it is 20. The hull keeps `10 <= size <= 20`.
*)

(** The interval of `size` on each path. *)
Definition size_then : interval := Itv 10 10.
Definition size_else : interval := Itv 20 20.

(**md
**The hull proves a bound both paths share.**

From the hull alone, the range rule proves `9 < size`, so the indexing after the join needs no
run-time check. The hull costs two integers for `size`, and would cost two integers after any
number of branches.

- [x:] the variable that holds `size`.
*)
Theorem hull_proves_the_shared_bound (x : var) :
  lt_rule 9 (hull size_then size_else) = true /\
  forall st, in_itv (st x) (hull size_then size_else) -> beval st (BLt (ANum 9) (AVar x)) = true.
Proof.
  split; [reflexivity |]. intros st H. simpl. apply Z.ltb_lt.
  apply (lt_rule_sound 9 (hull size_then size_else)); [reflexivity | exact H].
Qed.

(**md
**The claim that the hull keeps every fact the two paths share is false.**

`size <> 15` holds on both paths, since `size` is 10 or 20. The hull admits 15, so the fact cannot
be recovered from it. A later obligation that needs it, such as the requirement of a division by
`size - 15`, is then not discharged by the range analysis: it goes to a more expensive stage, it
becomes a run-time check, or the program is rejected. This is the precision the hull trades for
its constant storage.
*)
Theorem hull_is_exact_falsified :
  ~ (forall (i j : interval) (x : var) (b : bexp),
       (forall st, in_itv (st x) i \/ in_itv (st x) j -> beval st b = true) ->
       forall st, in_itv (st x) (hull i j) -> beval st b = true).
Proof.
  intros H.
  assert (Both : forall st, in_itv (st 0%nat) size_then \/ in_itv (st 0%nat) size_else ->
                            beval st (BNot (BEq (AVar 0%nat) (ANum 15))) = true).
  { intros st Hst. unfold in_itv in Hst. simpl in Hst. simpl.
    assert (E : st 0%nat = 10 \/ st 0%nat = 20) by lia.
    destruct E as [E | E]; rewrite E; reflexivity. }
  assert (In15 : in_itv ((fun _ => 15) 0%nat) (hull size_then size_else)).
  { unfold in_itv. simpl. lia. }
  pose proof (H size_then size_else 0%nat _ Both (fun _ => 15) In15) as F.
  discriminate F.
Qed.

(**md ## A disjunctive join

The exact alternative to the hull keeps the facts of each path and joins them by disjunction. In
the chain, the branch conditions read a variable no branch writes, so the facts of each path are
facts about the state after the chain.
*)

(** The conjunction of a list of facts. *)
Fixpoint all_of (G : list bexp) : bexp :=
  match G with
  | [] => BTrue
  | g :: G' => BAnd g (all_of G')
  end.

(** The disjunction of the conjunctions of a list of environments.
    - [E:] the environments, one per path. *)
Fixpoint any_of (E : list (list bexp)) : bexp :=
  match E with
  | [] => BFalse
  | G :: E' => BOr (all_of G) (any_of E')
  end.

Lemma all_of_holds (st : state) (G : list bexp) : beval st (all_of G) = true <-> holds st G.
Proof.
  induction G as [| g G IH]; simpl.
  - split; [intros _; apply holds_nil | reflexivity].
  - rewrite andb_true_iff, IH, holds_cons. reflexivity.
Qed.

(**md
**A disjunctive join is exact for the facts it keeps.**

The disjunction holds in a state exactly when the facts of some path do. Nothing that the paths
know is lost at the join.

- [E:] the environments, one per path.
*)
Theorem disjunctive_join_exact (E : list (list bexp)) (st : state) :
  beval st (any_of E) = true <-> exists G, In G E /\ holds st G.
Proof.
  induction E as [| G E IH]; simpl.
  - split; [discriminate | intros [G [[] _]]].
  - rewrite orb_true_iff, IH, all_of_holds. split.
    + intros [H | [G' [HG' H]]]; [exists G; auto | exists G'; auto].
    + intros [G' [[<- | HG'] H]]; [left; exact H | right; exists G'; auto].
Qed.

Lemma any_of_size (E : list (list bexp)) : (length E <= bsize (any_of E))%nat.
Proof. induction E as [| G E IH]; simpl; lia. Qed.

(**md
**A disjunctive join grows with the number of paths.**

After `k` branches the disjunction has at least `2^k` nodes. Exactness at the join costs the same
storage as keeping one environment per path, so the choice between the hull and an exact join is a
choice between compiler storage and the facts the compiler keeps.
*)
Theorem disjunctive_join_grows (k : nat) : (2 ^ k <= bsize (any_of (paths (chain k))))%nat.
Proof.
  rewrite <- path_environments_double. apply any_of_size.
Qed.
