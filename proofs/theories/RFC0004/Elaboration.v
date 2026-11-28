From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From Clef Require Import RFC0004.Language.
Open Scope Z_scope.

(**md # Elaboration

What the compiler does with an obligation once it has one. This module is the core of the RFC's
cost argument, because it is where an obligation either disappears from the emitted program or
becomes a check that runs.

The compiler walks a body forwards and keeps a list of facts: the guards of the branches it is
in, the requirements it has already met, the equations its assignments establish, and the `ensure`
of every function it has called. At each obligation it asks a *prover* whether the facts settle
it.

| Obligation | Settled by the facts | Not settled |
|---|---|---|
| A primitive's requirement | Nothing is emitted | A check is inserted, or the program is rejected |
| `prove P` | Nothing is emitted | The program is rejected |
| `assert P` | The check is removed | The check stays |
| A callee's `require` | Nothing is emitted | A check is inserted at the call, or the program is rejected |
| A loop's `invariant` | Nothing is emitted | The program is rejected |

Whether an unsettled requirement is rejected or checked is a *policy*, and a decision of the RFC.
A function's contract is used at every call in place of its body, and its body is elaborated once,
assuming its `require`, and must establish its `ensure`. Recursive calls use the contract too.

Four theorems carry the argument.

- `elaborated_program_never_goes_wrong`: the emitted program never runs an operation outside its
  requirement, so every check that was left out was safe to leave out.
- `elaboration_only_turns_wrong_into_trap`: the emitted program does what the source does on
  every run, except that a run on which the source would go wrong traps instead.
- `stronger_prover_emits_fewer_checks` and `stronger_prover_never_executes_more_checks`: a better
  prover never costs the emitted program storage or instructions. The facts it keeps do not depend
  on the prover at all.

The last section works the conversation's own examples: a declared `require` against a validation
function, a constant argument, a guard, one check serving several uses, and a `modifies` clause.
*)

(**md ## Provers

A prover is a function from facts and an obligation to an answer. It is sound when every
obligation it accepts holds in every state the facts describe. The cascade of
[Discharge](Clef.RFC0004.Discharge.html) is one prover. The elaborator also accepts any obligation
that is already one of its facts, which is the cheapest stage of all.
*)

Definition prover : Type := list bexp -> bexp -> bool.

(** A prover accepts only what follows from its facts. *)
Definition sound (pv : prover) : Prop :=
  forall G b st, pv G b = true -> holds st G -> beval st b = true.

(** One prover is stronger than another when it accepts everything the other accepts. *)
Definition stronger (pv2 pv1 : prover) : Prop :=
  forall G b, pv1 G b = true -> pv2 G b = true.

(** An obligation that is already a fact. *)
Definition known (G : list bexp) (b : bexp) : bool := existsb (bexp_eqb b) G.

(** What the elaborator accepts: a known fact, or what the prover accepts. *)
Definition proves (pv : prover) (G : list bexp) (b : bexp) : bool := known G b || pv G b.

Lemma known_in (G : list bexp) (b : bexp) : known G b = true -> In b G.
Proof.
  unfold known. intros H. apply existsb_exists in H as [g [Hg Hb]].
  apply bexp_eqb_true in Hb. subst. auto.
Qed.

Lemma in_known (G : list bexp) (b : bexp) : In b G -> known G b = true.
Proof.
  intros H. unfold known. apply existsb_exists. exists b. split; auto.
  apply bexp_eqb_true. reflexivity.
Qed.

Lemma proves_sound (pv : prover) (G : list bexp) (b : bexp) (st : state) :
  sound pv -> proves pv G b = true -> holds st G -> beval st b = true.
Proof.
  unfold proves. intros Hs H HG. apply orb_true_iff in H as [H | H].
  - apply HG. apply known_in. auto.
  - apply (Hs G b st H HG).
Qed.

Lemma proves_stronger (pv1 pv2 : prover) (G : list bexp) (b : bexp) :
  stronger pv2 pv1 -> proves pv1 G b = true -> proves pv2 G b = true.
Proof.
  unfold proves. intros Hs H.
  apply orb_true_iff in H as [H | H]; apply orb_true_iff; [left | right]; auto.
Qed.

(**md ## Facts across writes, branches and loops

A write to `x` forgets every fact that reads `x`. An assignment `x := a` whose right side does not
read `x` adds the fact `x = a`, which is how a constant argument reaches a callee's `require`. At
the end of an `if` only the facts both branches keep survive. A loop keeps, besides its invariant,
only the facts its body cannot change: those that read no variable the body may write.
*)

(** The facts that survive a write to [x]. *)
Definition kill (x : var) (G : list bexp) : list bexp :=
  filter (fun g => negb (mentions x g)) G.

(** The facts that survive writes to every variable in [xs]. *)
Definition kill_all (xs : list var) (G : list bexp) : list bexp :=
  filter (fun g => negb (existsb (fun x => mentions x g) xs)) G.

(** The facts other than [b]. *)
Definition forget (b : bexp) (G : list bexp) : list bexp :=
  filter (fun g => negb (bexp_eqb g b)) G.

(** The fact an assignment establishes, when its right side does not read its target. *)
Definition eq_fact (x : var) (a : aexp) : list bexp :=
  if amentions x a then [] else [BEq (AVar x) a].

(** The facts both branches of an `if` keep. *)
Definition join (G1 G2 : list bexp) : list bexp := filter (known G2) G1.

(** The facts a loop keeps beside its invariant. *)
Definition loop_frame (P : program) (inv : bexp) (c : stmt) (G : list bexp) : list bexp :=
  kill_all (assigned P c) (forget inv G).

(* Proofs reason about these by their lemmas, not by unfolding them. *)
Arguments known : simpl never.
Arguments proves : simpl never.
Arguments kill : simpl never.
Arguments kill_all : simpl never.
Arguments forget : simpl never.
Arguments eq_fact : simpl never.
Arguments join : simpl never.
Arguments loop_frame : simpl never.

(**md ## The elaboration

`policy` says what happens to a requirement the facts do not settle. `Reject` refuses the program.
`Check` emits `assert` before the operation, so the run traps instead of going wrong. Neither
applies to `prove` or to an invariant, which are static by definition and are always rejected when
unproved.
*)

Inductive policy : Type := Reject | Check.

(** The statement emitted for an operation [c] that requires [r]. *)
Definition guard (pv : prover) (pol : policy) (G : list bexp) (r : bexp) (c : stmt)
  : option stmt :=
  if proves pv G r then Some c
  else match pol with
       | Reject => None
       | Check => Some (SSeq (SAssert r) c)
       end.

(** The elaboration of a statement under facts [G]: the emitted statement and the facts that hold
    after it, or [None] when the program is rejected.
    - [pv:] the prover.
    - [pol:] what to do with an unsettled requirement.
    - [P:] the program, for the contracts of callees.
    - [G:] the facts before the statement.
    - [c:] the statement. *)
Fixpoint elab (pv : prover) (pol : policy) (P : program) (G : list bexp) (c : stmt)
  : option (stmt * list bexp) :=
  match c with
  | SSkip => Some (SSkip, G)
  | SAssign x a => Some (SAssign x a, eq_fact x a ++ kill x G)
  | SPrim x r a =>
      match guard pv pol G r (SPrim x r a) with
      | Some c' => Some (c', eq_fact x a ++ kill x (r :: G))
      | None => None
      end
  | SSeq c1 c2 =>
      match elab pv pol P G c1 with
      | Some (c1', G1) =>
          match elab pv pol P G1 c2 with
          | Some (c2', G2) => Some (SSeq c1' c2', G2)
          | None => None
          end
      | None => None
      end
  | SIf b c1 c2 =>
      match elab pv pol P (b :: G) c1 with
      | Some (c1', G1) =>
          match elab pv pol P (BNot b :: G) c2 with
          | Some (c2', G2) => Some (SIf b c1' c2', join G1 G2)
          | None => None
          end
      | None => None
      end
  | SWhile b inv c0 =>
      if proves pv G inv then
        match elab pv pol P (b :: inv :: loop_frame P inv c0 G) c0 with
        | Some (c0', G1) =>
            if proves pv G1 inv
            then Some (SWhile b inv c0', BNot b :: inv :: loop_frame P inv c0 G)
            else None
        | None => None
        end
      else None
  | SProve b => if proves pv G b then Some (SSkip, b :: G) else None
  | SAssert b => if proves pv G b then Some (SSkip, b :: G) else Some (SAssert b, b :: G)
  | SCall f =>
      match guard pv pol G (pre (P f)) (SCall f) with
      | Some c' => Some (c', post (P f) :: kill_all (modifies (P f)) G)
      | None => None
      end
  end.

(**md ## Functions

A body is elaborated once, from the single fact its `require` gives, and its last facts must
settle its `ensure`. It may write only what its `modifies` clause lists. The emitted program keeps
each elaborated body and replaces every contract with `true`: a contract has no run-time form.
*)

(** Whether every variable of [xs] is in [ys]. *)
Definition subset (xs ys : list var) : bool :=
  forallb (fun x => existsb (Nat.eqb x) ys) xs.

(** The elaborated body of a function, or [None] when it does not meet its contract. *)
Definition elab_fun (pv : prover) (pol : policy) (P : program) (f : nat) : option stmt :=
  match elab pv pol P [pre (P f)] (body (P f)) with
  | Some (c', G) =>
      if proves pv G (post (P f)) && subset (assigned P (body (P f))) (modifies (P f))
      then Some c'
      else None
  | None => None
  end.

(** Every function of [P] elaborates, and [B] holds the results. *)
Definition verified (pv : prover) (pol : policy) (P : program) (B : nat -> stmt) : Prop :=
  forall f, elab_fun pv pol P f = Some (B f).

(** The emitted program: the elaborated bodies, with every contract erased to `true`. *)
Definition target (P : program) (B : nat -> stmt) : program :=
  fun f => Fdecl (B f) BTrue BTrue (modifies (P f)).

(**md ## Lemmas about facts *)

Ltac crush_elab :=
  repeat match goal with
  | H : context [match ?e with _ => _ end] |- _ => destruct e eqn:?
  | H : Some _ = Some _ |- _ => inversion H; clear H; subst
  | H : None = Some _ |- _ => discriminate H
  | H : Some _ = None |- _ => discriminate H
  | H : (_, _) = (_, _) |- _ => inversion H; clear H; subst
  end.

Lemma holds_kill (st : state) (x : var) (v : Z) (G : list bexp) :
  holds st G -> holds (update st x v) (kill x G).
Proof.
  intros H g Hg. unfold kill in Hg. apply filter_In in Hg as [Hg Hm].
  apply negb_true_iff in Hm. rewrite beval_update_other by auto. auto.
Qed.

Lemma holds_eq_fact (st : state) (x : var) (a : aexp) :
  holds (update st x (aeval st a)) (eq_fact x a).
Proof.
  unfold eq_fact. destruct (amentions x a) eqn:E.
  - apply holds_nil.
  - intros g [<- | []]. simpl. rewrite aeval_update_other by auto.
    unfold update. rewrite Nat.eqb_refl. apply Z.eqb_refl.
Qed.

Lemma kill_all_untouched (xs : list var) (G : list bexp) :
  forall g, In g (kill_all xs G) -> forall y, In y xs -> mentions y g = false.
Proof.
  intros g Hg y Hy. unfold kill_all in Hg. apply filter_In in Hg as [_ Hm].
  apply negb_true_iff in Hm. destruct (mentions y g) eqn:E; auto.
  assert (existsb (fun x => mentions x g) xs = true) as Ht.
  { apply existsb_exists. exists y. auto. }
  congruence.
Qed.

Lemma kill_all_incl (xs : list var) (G : list bexp) : incl (kill_all xs G) G.
Proof. intros g Hg. unfold kill_all in Hg. apply filter_In in Hg. tauto. Qed.

Lemma forget_incl (b : bexp) (G : list bexp) : incl (forget b G) G.
Proof. intros g Hg. unfold forget in Hg. apply filter_In in Hg. tauto. Qed.

Lemma holds_incl (st : state) (G G' : list bexp) : incl G' G -> holds st G -> holds st G'.
Proof. intros Hi H g Hg. apply H. apply Hi. auto. Qed.

Lemma join_left (G1 G2 : list bexp) : incl (join G1 G2) G1.
Proof. intros g Hg. unfold join in Hg. apply filter_In in Hg. tauto. Qed.

Lemma join_right (G1 G2 : list bexp) : incl (join G1 G2) G2.
Proof.
  intros g Hg. unfold join in Hg. apply filter_In in Hg as [_ Hk]. apply known_in. auto.
Qed.

Lemma loop_frame_incl (P : program) (inv c : _) (G : list bexp) :
  incl (loop_frame P inv c G) G.
Proof.
  intros g Hg. apply forget_incl with (b := inv). apply kill_all_incl with (xs := assigned P c).
  exact Hg.
Qed.

Lemma filter_twice {A : Type} (p q : A -> bool) (l : list A) :
  filter q (filter p (filter q (filter p l))) = filter q (filter p l).
Proof.
  induction l as [| a l IH]; simpl; auto.
  destruct (p a) eqn:Ep; destruct (q a) eqn:Eq;
    do 4 (simpl; rewrite ?Ep, ?Eq); first [apply IH | f_equal; apply IH].
Qed.

(** The facts a loop keeps are the same when it is entered again from them and its invariant. *)
Lemma loop_frame_stable (P : program) (inv : bexp) (c : stmt) (G : list bexp) :
  loop_frame P inv c (inv :: loop_frame P inv c G) = loop_frame P inv c G.
Proof.
  unfold loop_frame, forget, kill_all. simpl.
  assert (bexp_eqb inv inv = true) as E by (apply bexp_eqb_true; reflexivity).
  rewrite E. simpl. apply filter_twice.
Qed.

(**md ## What each emitted statement came from

Each lemma here reads an emitted statement back to the source statement it was elaborated from.
*)

Section Inversion.

Variables (pv : prover) (pol : policy) (P : program) (G : list bexp) (c : stmt) (G' : list bexp).

Lemma inv_skip :
  elab pv pol P G c = Some (SSkip, G') ->
  (c = SSkip /\ G' = G) \/
  (exists b, (c = SProve b \/ c = SAssert b) /\ proves pv G b = true /\ G' = b :: G).
Proof.
  intros H; destruct c; simpl in H; unfold guard in H; crush_elab.
  - left; auto.
  - right. exists b. repeat split; auto.
  - right. exists b. repeat split; auto.
Qed.

Lemma inv_assign (x : var) (a : aexp) :
  elab pv pol P G c = Some (SAssign x a, G') ->
  c = SAssign x a /\ G' = eq_fact x a ++ kill x G.
Proof. intros H; destruct c; simpl in H; unfold guard in H; crush_elab; repeat split; auto. Qed.

Lemma inv_prim (x : var) (r : bexp) (a : aexp) :
  elab pv pol P G c = Some (SPrim x r a, G') ->
  c = SPrim x r a /\ proves pv G r = true /\ G' = eq_fact x a ++ kill x (r :: G).
Proof. intros H; destruct c; simpl in H; unfold guard in H; crush_elab; repeat split; auto. Qed.

Lemma inv_seq (c1' c2' : stmt) :
  elab pv pol P G c = Some (SSeq c1' c2', G') ->
  (exists c1 c2 G1, c = SSeq c1 c2 /\ elab pv pol P G c1 = Some (c1', G1) /\
                    elab pv pol P G1 c2 = Some (c2', G')) \/
  (exists x r a, c = SPrim x r a /\ pol = Check /\ proves pv G r = false /\
                 c1' = SAssert r /\ c2' = SPrim x r a /\ G' = eq_fact x a ++ kill x (r :: G)) \/
  (exists f, c = SCall f /\ pol = Check /\ proves pv G (pre (P f)) = false /\
             c1' = SAssert (pre (P f)) /\ c2' = SCall f /\
             G' = post (P f) :: kill_all (modifies (P f)) G).
Proof.
  intros H; destruct c; simpl in H; unfold guard in H; crush_elab.
  - right; left. do 3 eexists. repeat split; eauto.
  - left. do 3 eexists. repeat split; eauto.
  - right; right. eexists. repeat split; eauto.
Qed.

Lemma inv_if (b : bexp) (c1' c2' : stmt) :
  elab pv pol P G c = Some (SIf b c1' c2', G') ->
  exists c1 c2 G1 G2, c = SIf b c1 c2 /\ elab pv pol P (b :: G) c1 = Some (c1', G1) /\
    elab pv pol P (BNot b :: G) c2 = Some (c2', G2) /\ G' = join G1 G2.
Proof.
  intros H; destruct c; simpl in H; unfold guard in H; crush_elab.
  do 4 eexists. repeat split; eauto.
Qed.

Lemma inv_while (b inv : bexp) (c0' : stmt) :
  elab pv pol P G c = Some (SWhile b inv c0', G') ->
  exists c0 G1, c = SWhile b inv c0 /\ proves pv G inv = true /\
    elab pv pol P (b :: inv :: loop_frame P inv c0 G) c0 = Some (c0', G1) /\
    proves pv G1 inv = true /\ G' = BNot b :: inv :: loop_frame P inv c0 G.
Proof.
  intros H; destruct c; simpl in H; unfold guard in H; crush_elab.
  do 2 eexists. repeat split; eauto.
Qed.

Lemma inv_prove (b : bexp) : elab pv pol P G c = Some (SProve b, G') -> False.
Proof. intros H; destruct c; simpl in H; unfold guard in H; crush_elab. Qed.

Lemma inv_assert (b : bexp) :
  elab pv pol P G c = Some (SAssert b, G') ->
  c = SAssert b /\ proves pv G b = false /\ G' = b :: G.
Proof. intros H; destruct c; simpl in H; unfold guard in H; crush_elab; repeat split; auto. Qed.

Lemma inv_call (f : nat) :
  elab pv pol P G c = Some (SCall f, G') ->
  c = SCall f /\ proves pv G (pre (P f)) = true /\
  G' = post (P f) :: kill_all (modifies (P f)) G.
Proof. intros H; destruct c; simpl in H; unfold guard in H; crush_elab; repeat split; auto. Qed.

End Inversion.

(**md ## The emitted program is framed

Elaboration adds and removes checks and nothing else, so an emitted body writes what its source
writes. The `modifies` check on each body then makes the emitted program framed, and the facts a
call keeps are true after it.
*)

Lemma elab_assigned (pv : prover) (pol : policy) (P : program) (B : nat -> stmt) :
  forall c G c' G', elab pv pol P G c = Some (c', G') ->
  assigned (target P B) c' = assigned P c.
Proof.
  induction c; intros G c' G' H; simpl in H; unfold guard in H; crush_elab; simpl; auto.
  - erewrite IHc1, IHc2 by eauto. reflexivity.
  - erewrite IHc1, IHc2 by eauto. reflexivity.
  - erewrite IHc by eauto. reflexivity.
Qed.

Lemma subset_spec (xs ys : list var) : subset xs ys = true -> forall x, In x xs -> In x ys.
Proof.
  unfold subset. intros H x Hx. rewrite forallb_forall in H. specialize (H x Hx).
  apply existsb_exists in H as [y [Hy E]]. apply Nat.eqb_eq in E. subst. auto.
Qed.

Lemma verified_body (pv : prover) (pol : policy) (P : program) (B : nat -> stmt) (f : nat) :
  verified pv pol P B ->
  exists Gf, elab pv pol P [pre (P f)] (body (P f)) = Some (B f, Gf) /\
    proves pv Gf (post (P f)) = true /\
    subset (assigned P (body (P f))) (modifies (P f)) = true.
Proof.
  intros Hv. specialize (Hv f). unfold elab_fun in Hv.
  destruct (elab pv pol P [pre (P f)] (body (P f))) as [[c' Gf] |] eqn:E; [| discriminate].
  destruct (proves pv Gf (post (P f))) eqn:E1; destruct (subset _ _) eqn:E2;
    simpl in Hv; try discriminate.
  inversion Hv; subst. exists Gf. auto.
Qed.

Lemma target_framed (pv : prover) (pol : policy) (P : program) (B : nat -> stmt) :
  verified pv pol P B -> framed (target P B).
Proof.
  intros Hv f y Hy. destruct (verified_body pv pol P B f Hv) as [Gf [He [_ Hsub]]].
  change (In y (assigned (target P B) (B f))) in Hy.
  rewrite (elab_assigned pv pol P B _ _ _ _ He) in Hy.
  change (In y (modifies (P f))). apply (subset_spec _ _ Hsub y Hy).
Qed.

Lemma assigned_target_call (P : program) (B : nat -> stmt) (f : nat) :
  assigned (target P B) (SCall f) = modifies (P f).
Proof. reflexivity. Qed.

(** Facts about variables a call does not modify are true after it. *)
Lemma holds_after_call (P : program) (B : nat -> stmt) (f : nat) (st st' : state) (n : nat)
  (G : list bexp) :
  framed (target P B) -> exec (target P B) (SCall f) st (Done st') n -> holds st G ->
  holds st' (kill_all (modifies (P f)) G).
Proof.
  intros HF H HG. apply (holds_after_frame (target P B) (SCall f) st st' n); auto.
  - apply (holds_incl st G); auto. apply kill_all_incl.
  - intros g Hg y Hy. rewrite assigned_target_call in Hy.
    apply (kill_all_untouched _ _ g Hg y Hy).
Qed.

(** Facts the loop keeps are true after a run of its body. *)
Lemma holds_after_body (pv : prover) (pol : policy) (P : program) (B : nat -> stmt)
  (inv : bexp) (c0 c0' : stmt) (G G0 G1 : list bexp) (st st' : state) (n : nat) :
  framed (target P B) -> elab pv pol P G0 c0 = Some (c0', G1) ->
  exec (target P B) c0' st (Done st') n -> holds st (loop_frame P inv c0 G) ->
  holds st' (loop_frame P inv c0 G).
Proof.
  intros HF He H HG. apply (holds_after_frame (target P B) c0' st st' n); auto.
  intros g Hg y Hy. rewrite (elab_assigned pv pol P B _ _ _ _ He) in Hy.
  unfold loop_frame in Hg. apply (kill_all_untouched _ _ g Hg y Hy).
Qed.

Lemma proves_known (pv : prover) (G : list bexp) (b : bexp) :
  In b G -> proves pv G b = true.
Proof. intros H. unfold proves. rewrite (in_known G b H). reflexivity. Qed.

(** A loop entered again from its invariant and the facts it keeps elaborates as before. *)
Lemma elab_while_reentry (pv : prover) (pol : policy) (P : program) (G G' : list bexp)
  (b inv : bexp) (c0 c0' : stmt) :
  elab pv pol P G (SWhile b inv c0) = Some (SWhile b inv c0', G') ->
  elab pv pol P (inv :: loop_frame P inv c0 G) (SWhile b inv c0) = Some (SWhile b inv c0', G').
Proof.
  intros He. pose proof He as He0.
  apply inv_while in He0 as [c1 [G1 [Hc [Hinv [E [Hinv1 ->]]]]]]. inversion Hc; subst.
  simpl. rewrite (proves_known pv _ inv) by (left; reflexivity).
  rewrite loop_frame_stable, E, Hinv1. reflexivity.
Qed.

(**md ## Safety

The emitted program never goes wrong from a state that satisfies the facts it was elaborated
under. A call whose `require` holds returns in a state where its `ensure` holds. The proof is one
induction over the run of the emitted program. A recursive call is a smaller part of the run that
contains it, so the contract of a recursive function serves as its own induction hypothesis, as
the conversation proposed. No termination measure is needed for this, because a run that does not
end has no derivation: the claim is partial correctness. [Induction](Clef.RFC0004.Induction.html)
says what a measure adds.
*)

Lemma safety (pv : prover) (pol : policy) (P : program) (B : nat -> stmt) :
  sound pv -> verified pv pol P B ->
  forall c' st o n, exec (target P B) c' st o n ->
    (forall f, c' = SCall f -> beval st (pre (P f)) = true ->
       o <> Wrong /\ forall st', o = Done st' -> beval st' (post (P f)) = true) /\
    (forall c G G', elab pv pol P G c = Some (c', G') -> holds st G ->
       o <> Wrong /\ forall st', o = Done st' -> holds st' G').
Proof.
  intros Hs Hv.
  pose proof (target_framed pv pol P B Hv) as HF.
  intros c' st o n H. induction H.
  - (* skip *)
    split; [intros f Hf; discriminate |].
    intros c G G' He HG. apply inv_skip in He as [[-> ->] | [b [_ [Hb ->]]]].
    + split; [discriminate | intros st' Ho; inversion Ho; subst; auto].
    + split; [discriminate | intros st' Ho; inversion Ho; subst].
      apply holds_cons. split; auto. apply (proves_sound pv G b st' Hs Hb HG).
  - (* assignment *)
    split; [intros f Hf; discriminate |].
    intros c G G' He HG. apply inv_assign in He as [-> ->].
    split; [discriminate | intros st' Ho; inversion Ho; subst].
    apply holds_app. split; [apply holds_eq_fact | apply holds_kill; auto].
  - (* primitive *)
    split; [intros f Hf; discriminate |].
    intros c G G' He HG. apply inv_prim in He as [-> [Hr ->]].
    split; [discriminate | intros st' Ho; inversion Ho; subst].
    apply holds_app. split; [apply holds_eq_fact | apply holds_kill; apply holds_cons; auto].
  - (* primitive outside its requirement *)
    split; [intros f Hf; discriminate |].
    intros c G G' He HG. apply inv_prim in He as [-> [Hr ->]].
    exfalso. pose proof (proves_sound pv G r st Hs Hr HG). congruence.
  - (* sequence *)
    split; [intros f Hf; discriminate |].
    destruct IHexec1 as [_ IH1]. destruct IHexec2 as [IH2c IH2].
    intros c G G' He HG.
    apply inv_seq in He as [[c1s [c2s [G1 [-> [E1 E2]]]]]
                           | [[x [r [a [-> [_ [_ [-> [-> ->]]]]]]]]
                           | [f [-> [_ [_ [-> [-> ->]]]]]]]].
    + destruct (IH1 c1s G G1 E1 HG) as [_ Hd]. apply (IH2 c2s G1 G' E2 (Hd st1 eq_refl)).
    + match goal with H : exec _ (SAssert _) _ _ _ |- _ => inversion H; subst; clear H end.
      match goal with H : exec _ (SPrim _ _ _) _ _ _ |- _ => inversion H; subst; clear H end.
      * split; [discriminate | intros st' Ho; inversion Ho; subst].
        apply holds_app. split; [apply holds_eq_fact | apply holds_kill; apply holds_cons; auto].
      * congruence.
    + match goal with H : exec _ (SAssert _) _ _ _ |- _ => inversion H; subst; clear H end.
      destruct (IH2c f eq_refl ltac:(assumption)) as [Hnw Hpost].
      split; auto. intros st' Ho. subst o.
      apply holds_cons. split; [apply Hpost; auto |].
      apply (holds_after_call P B f st1 st' n2 G HF); auto.
  - (* sequence that stops *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IH1].
    intros c G G' He HG.
    apply inv_seq in He as [[c1s [c2s [G1 [-> [E1 E2]]]]]
                           | [[x [r [a [-> [_ [_ [-> [-> ->]]]]]]]]
                           | [f [-> [_ [_ [-> [-> ->]]]]]]]].
    + destruct (IH1 c1s G G1 E1 HG) as [Hnw _]. split; auto.
      intros st' Ho; subst o; simpl in *; contradiction.
    + match goal with H : exec _ (SAssert _) _ _ _ |- _ => inversion H; subst; clear H end;
        simpl in *; try contradiction.
      split; [discriminate | intros st' Ho; discriminate].
    + match goal with H : exec _ (SAssert _) _ _ _ |- _ => inversion H; subst; clear H end;
        simpl in *; try contradiction.
      split; [discriminate | intros st' Ho; discriminate].
  - (* if, then branch *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IH].
    intros c G G' He HG. apply inv_if in He as [c1s [c2s [G1 [G2 [-> [E1 [E2 ->]]]]]]].
    assert (holds st (b :: G)) as HG1 by (apply holds_cons; auto).
    destruct (IH c1s (b :: G) G1 E1 HG1) as [Hnw Hd].
    split; auto. intros st' Ho. apply (holds_incl st' G1); [apply join_left | auto].
  - (* if, else branch *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IH].
    intros c G G' He HG. apply inv_if in He as [c1s [c2s [G1 [G2 [-> [E1 [E2 ->]]]]]]].
    assert (holds st (BNot b :: G)) as HG2
      by (apply holds_cons; split; [simpl; apply negb_true_iff; assumption | auto]).
    destruct (IH c2s (BNot b :: G) G2 E2 HG2) as [Hnw Hd].
    split; auto. intros st' Ho. apply (holds_incl st' G2); [apply join_right | auto].
  - (* loop exit *)
    split; [intros f Hf; discriminate |].
    intros c' G G' He HG. apply inv_while in He as [c0 [G1 [-> [Hinv [E [Hinv1 ->]]]]]].
    split; [discriminate | intros st' Ho; inversion Ho; subst].
    apply holds_cons; split; [simpl; apply negb_true_iff; assumption |].
    apply holds_cons; split; [apply (proves_sound pv G inv st' Hs Hinv HG) |].
    apply (holds_incl st' G); [apply loop_frame_incl | auto].
  - (* loop iteration *)
    split; [intros f Hf; discriminate |].
    destruct IHexec1 as [_ IHb]. destruct IHexec2 as [_ IHw].
    intros c' G G' He HG. pose proof He as He0.
    apply inv_while in He as [c0 [G1 [-> [Hinv [E [Hinv1 ->]]]]]].
    assert (HF0 : holds st (loop_frame P inv c0 G))
      by (apply (holds_incl st G); [apply loop_frame_incl | auto]).
    assert (Hb : holds st (b :: inv :: loop_frame P inv c0 G)).
    { apply holds_cons; split; auto. apply holds_cons; split; auto.
      apply (proves_sound pv G inv st Hs Hinv HG). }
    destruct (IHb c0 _ G1 E Hb) as [_ Hd]. specialize (Hd st1 eq_refl).
    assert (HF1 : holds st1 (loop_frame P inv c0 G))
      by (eapply holds_after_body; eauto).
    assert (Hi1 : beval st1 inv = true) by (apply (proves_sound pv G1 inv st1 Hs Hinv1 Hd)).
    apply (IHw (SWhile b inv c0) (inv :: loop_frame P inv c0 G)).
    + apply elab_while_reentry. exact He0.
    + apply holds_cons; auto.
  - (* loop body that stops *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IHb].
    intros c' G G' He HG. apply inv_while in He as [c0 [G1 [-> [Hinv [E [Hinv1 ->]]]]]].
    assert (Hb : holds st (b :: inv :: loop_frame P inv c0 G)).
    { apply holds_cons; split; auto. apply holds_cons; split.
      - apply (proves_sound pv G inv st Hs Hinv HG).
      - apply (holds_incl st G); [apply loop_frame_incl | auto]. }
    destruct (IHb c0 _ G1 E Hb) as [Hnw _]. split; auto.
    intros st' Ho; subst o; simpl in *; contradiction.
  - (* prove: never emitted *)
    split; [intros f Hf; discriminate |].
    intros c G G' He HG. exfalso. apply (inv_prove pv pol P G c G' b He).
  - split; [intros f Hf; discriminate |].
    intros c G G' He HG. exfalso. apply (inv_prove pv pol P G c G' b He).
  - (* check that passes *)
    split; [intros f Hf; discriminate |].
    intros c G G' He HG. apply inv_assert in He as [-> [_ ->]].
    split; [discriminate | intros st' Ho; inversion Ho; subst; apply holds_cons; auto].
  - (* check that traps *)
    split; [intros f Hf; discriminate |].
    intros c G G' He HG. split; [discriminate | intros st' Ho; discriminate].
  - (* call whose erased requirement fails: impossible *)
    exfalso. match goal with H : beval _ (pre (target _ _ _)) = false |- _ =>
      cbv [target pre] in H; simpl in H; discriminate end.
  - (* call *)
    destruct IHexec as [_ IHb].
    assert (Hcall : beval st (pre (P f)) = true -> beval st' (post (P f)) = true).
    { intros Hpre. destruct (verified_body pv pol P B f Hv) as [Gf [Ef [Hpost _]]].
      assert (HG0 : holds st [pre (P f)]) by (apply holds_cons; split; [auto | apply holds_nil]).
      destruct (IHb (body (P f)) [pre (P f)] Gf Ef HG0) as [_ Hd].
      apply (proves_sound pv Gf (post (P f)) st' Hs Hpost (Hd st' eq_refl)). }
    split.
    + intros f0 Hf Hpre. inversion Hf; subst.
      split; [discriminate | intros st0 Ho; inversion Ho; subst; auto].
    + intros c G G' He HG. apply inv_call in He as [-> [Hpre ->]].
      split; [discriminate | intros st0 Ho; inversion Ho; subst].
      apply holds_cons. split.
      * apply Hcall. apply (proves_sound pv G _ st Hs Hpre HG).
      * apply (holds_after_call P B f st st0 n G HF); [eapply XCall; eauto | auto].
  - (* call whose erased guarantee fails: impossible *)
    exfalso. match goal with H : beval _ (post (target _ _ _)) = false |- _ =>
      cbv [target post] in H; simpl in H; discriminate end.
  - (* call that stops *)
    destruct IHexec as [_ IHb].
    assert (Hcall : beval st (pre (P f)) = true -> o <> Wrong).
    { intros Hpre. destruct (verified_body pv pol P B f Hv) as [Gf [Ef _]].
      assert (HG0 : holds st [pre (P f)]) by (apply holds_cons; split; [auto | apply holds_nil]).
      destruct (IHb (body (P f)) [pre (P f)] Gf Ef HG0) as [Hnw _]. auto. }
    split.
    + intros f0 Hf Hpre. inversion Hf; subst.
      split; [auto | intros st0 Ho; subst; simpl in *; contradiction].
    + intros c G G' He HG. apply inv_call in He as [-> [Hpre ->]].
      split; [apply Hcall; apply (proves_sound pv G _ st Hs Hpre HG) |].
      intros st0 Ho; subst; simpl in *; contradiction.
Qed.

(**md
**The emitted program never runs an operation outside its requirement.**

Every requirement the elaborator left without a check was settled by facts that hold, and every
other one is checked before the operation. So a requirement costs the emitted program a check only
where the prover could not settle it, and costs nothing where it could. This holds for loops, for
calls, and for recursive calls, whose contracts are used as their own induction hypothesis.

- [pv:] the prover, which must be sound.
- [pol:] what was done with unsettled requirements.
- [P:] the source program.
- [B:] its elaborated bodies.
*)
Theorem elaborated_program_never_goes_wrong (pv : prover) (pol : policy) (P : program)
  (B : nat -> stmt) :
  sound pv -> verified pv pol P B ->
  forall c c' G G', elab pv pol P G c = Some (c', G') ->
  forall st o n, holds st G -> exec (target P B) c' st o n ->
  o <> Wrong /\ forall st', o = Done st' -> holds st' G'.
Proof.
  intros Hs Hv c c' G G' He st o n HG H.
  apply (proj2 (safety pv pol P B Hs Hv c' st o n H) c G G' He HG).
Qed.

(**md ## Refinement

Leaving a check out is safe. Putting one in must not change a correct program. The emitted program
ends every run the way the source does, except that where the source would go wrong, by an
operation outside its requirement or a broken `require`, the emitted program traps at a check
instead.
*)

(** An outcome with going wrong replaced by a trap. *)
Definition trapped (o : outcome) : outcome :=
  match o with Wrong => Trap | _ => o end.

Lemma stops_trapped (o : outcome) : stops o -> stops (trapped o).
Proof. destruct o; simpl; auto. Qed.

Lemma refinement (pv : prover) (pol : policy) (P : program) (B : nat -> stmt) :
  sound pv -> verified pv pol P B ->
  forall c st o n, exec P c st o n ->
    (forall f, c = SCall f -> beval st (pre (P f)) = true ->
       exists n', exec (target P B) (SCall f) st (trapped o) n') /\
    (forall G c' G', elab pv pol P G c = Some (c', G') -> holds st G ->
       exists n', exec (target P B) c' st (trapped o) n').
Proof.
  intros Hs Hv.
  pose proof (target_framed pv pol P B Hv) as HF.
  intros c st o n H. induction H.
  - split; [intros f Hf; discriminate |].
    intros G c' G' He HG. simpl in He. inversion He; subst. eexists. apply XSkip.
  - split; [intros f Hf; discriminate |].
    intros G c' G' He HG. simpl in He. inversion He; subst. eexists. apply XAssign.
  - (* primitive *)
    split; [intros f Hf; discriminate |].
    intros G c' G' He HG. simpl in He. unfold guard in He.
    destruct (proves pv G r) eqn:Hr; [| destruct pol]; inversion He; subst.
    + eexists. apply XPrim; auto.
    + eexists. eapply XSeq; [apply XAssert; auto | apply XPrim; auto].
  - (* primitive outside its requirement *)
    split; [intros f Hf; discriminate |].
    intros G c' G' He HG. simpl in He. unfold guard in He.
    destruct (proves pv G r) eqn:Hr; [| destruct pol]; inversion He; subst.
    + pose proof (proves_sound pv G r st Hs Hr HG). congruence.
    + eexists. apply XSeqStop; [apply XAssertTrap; auto | simpl; auto].
  - (* sequence *)
    split; [intros f Hf; discriminate |].
    destruct IHexec1 as [_ IH1]. destruct IHexec2 as [_ IH2].
    intros G c' G' He HG. simpl in He.
    destruct (elab pv pol P G c1) as [[c1' G1] |] eqn:E1; [| discriminate].
    destruct (elab pv pol P G1 c2) as [[c2' G2] |] eqn:E2; [| discriminate].
    inversion He; subst.
    destruct (IH1 G c1' G1 E1 HG) as [n1' R1]. simpl in R1.
    destruct (elaborated_program_never_goes_wrong pv pol P B Hs Hv c1 c1' G G1 E1 st _ _ HG R1)
      as [_ Hd].
    destruct (IH2 G1 c2' G' E2 (Hd st1 eq_refl)) as [n2' R2].
    eexists. eapply XSeq; eauto.
  - (* sequence that stops *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IH1].
    intros G c' G' He HG. simpl in He.
    destruct (elab pv pol P G c1) as [[c1' G1] |] eqn:E1; [| discriminate].
    destruct (elab pv pol P G1 c2) as [[c2' G2] |] eqn:E2; [| discriminate].
    inversion He; subst.
    destruct (IH1 G c1' G1 E1 HG) as [n1' R1].
    eexists. apply XSeqStop; [exact R1 | apply stops_trapped; auto].
  - (* if, then branch *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IH].
    intros G c' G' He HG. simpl in He.
    destruct (elab pv pol P (b :: G) c1) as [[c1' G1] |] eqn:E1; [| discriminate].
    destruct (elab pv pol P (BNot b :: G) c2) as [[c2' G2] |] eqn:E2; [| discriminate].
    inversion He; subst.
    destruct (IH (b :: G) c1' G1 E1 ltac:(apply holds_cons; auto)) as [n' R1].
    eexists. apply XIfTrue; eauto.
  - (* if, else branch *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IH].
    intros G c' G' He HG. simpl in He.
    destruct (elab pv pol P (b :: G) c1) as [[c1' G1] |] eqn:E1; [| discriminate].
    destruct (elab pv pol P (BNot b :: G) c2) as [[c2' G2] |] eqn:E2; [| discriminate].
    inversion He; subst.
    assert (holds st (BNot b :: G)) as HG2
      by (apply holds_cons; split; [simpl; apply negb_true_iff; assumption | auto]).
    destruct (IH (BNot b :: G) c2' G2 E2 HG2) as [n' R2].
    eexists. apply XIfFalse; eauto.
  - (* loop exit *)
    split; [intros f Hf; discriminate |].
    intros G c' G' He HG. simpl in He.
    destruct (proves pv G inv) eqn:Hinv; [| discriminate].
    destruct (elab pv pol P (b :: inv :: loop_frame P inv c G) c) as [[c0' G1] |] eqn:E;
      [| discriminate].
    destruct (proves pv G1 inv) eqn:Hinv1; [| discriminate].
    inversion He; subst. eexists. apply XWhileEnd; auto.
  - (* loop iteration *)
    split; [intros f Hf; discriminate |].
    destruct IHexec1 as [_ IHb]. destruct IHexec2 as [_ IHw].
    intros G c' G' He HG. pose proof He as He0. simpl in He.
    destruct (proves pv G inv) eqn:Hinv; [| discriminate].
    destruct (elab pv pol P (b :: inv :: loop_frame P inv c G) c) as [[c0' G1] |] eqn:E;
      [| discriminate].
    destruct (proves pv G1 inv) eqn:Hinv1; [| discriminate].
    inversion He; subst.
    assert (Hb : holds st (b :: inv :: loop_frame P inv c G)).
    { apply holds_cons; split; auto. apply holds_cons; split.
      - apply (proves_sound pv G inv st Hs Hinv HG).
      - apply (holds_incl st G); [apply loop_frame_incl | auto]. }
    destruct (IHb _ c0' G1 E Hb) as [n1' R1]. simpl in R1.
    destruct (elaborated_program_never_goes_wrong pv pol P B Hs Hv c c0' _ G1 E st _ _ Hb R1)
      as [_ Hd]. specialize (Hd st1 eq_refl).
    assert (HF1 : holds st1 (loop_frame P inv c G)).
    { eapply holds_after_body; eauto. apply (holds_incl st G); [apply loop_frame_incl | auto]. }
    assert (Hi1 : beval st1 inv = true) by (apply (proves_sound pv G1 inv st1 Hs Hinv1 Hd)).
    destruct (IHw (inv :: loop_frame P inv c G) (SWhile b inv c0')
                (BNot b :: inv :: loop_frame P inv c G)
                (elab_while_reentry pv pol P G _ b inv c c0' He0)
                ltac:(apply holds_cons; auto)) as [n2' R2].
    eexists. eapply XWhileLoop; eauto.
  - (* loop body that stops *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IHb].
    intros G c' G' He HG. simpl in He.
    destruct (proves pv G inv) eqn:Hinv; [| discriminate].
    destruct (elab pv pol P (b :: inv :: loop_frame P inv c G) c) as [[c0' G1] |] eqn:E;
      [| discriminate].
    destruct (proves pv G1 inv) eqn:Hinv1; [| discriminate].
    inversion He; subst.
    assert (Hb : holds st (b :: inv :: loop_frame P inv c G)).
    { apply holds_cons; split; auto. apply holds_cons; split.
      - apply (proves_sound pv G inv st Hs Hinv HG).
      - apply (holds_incl st G); [apply loop_frame_incl | auto]. }
    destruct (IHb _ c0' G1 E Hb) as [n1' R1].
    eexists. apply XWhileStop; [auto | exact R1 | apply stops_trapped; auto].
  - (* prove *)
    split; [intros f Hf; discriminate |].
    intros G c' G' He HG. simpl in He.
    destruct (proves pv G b) eqn:Hb; inversion He; subst. eexists. apply XSkip.
  - split; [intros f Hf; discriminate |].
    intros G c' G' He HG. simpl in He.
    destruct (proves pv G b) eqn:Hb; inversion He; subst.
    pose proof (proves_sound pv G b st Hs Hb HG). congruence.
  - (* check that passes *)
    split; [intros f Hf; discriminate |].
    intros G c' G' He HG. simpl in He.
    destruct (proves pv G b) eqn:Hb; inversion He; subst; eexists.
    + apply XSkip.
    + apply XAssert; auto.
  - (* check that traps *)
    split; [intros f Hf; discriminate |].
    intros G c' G' He HG. simpl in He.
    destruct (proves pv G b) eqn:Hb; inversion He; subst.
    + pose proof (proves_sound pv G b st Hs Hb HG). congruence.
    + eexists. apply XAssertTrap; auto.
  - (* call whose requirement fails *)
    split; [intros f0 Hf Hpre; inversion Hf; subst; congruence |].
    intros G c' G' He HG. simpl in He. unfold guard in He.
    destruct (proves pv G (pre (P f))) eqn:Hr; [| destruct pol]; inversion He; subst.
    + pose proof (proves_sound pv G _ st Hs Hr HG). congruence.
    + eexists. apply XSeqStop; [apply XAssertTrap; auto | simpl; auto].
  - (* call *)
    destruct IHexec as [_ IHb].
    assert (Hcall : exists n', exec (target P B) (SCall f) st (Done st') n').
    { destruct (verified_body pv pol P B f Hv) as [Gf [Ef _]].
      destruct (IHb [pre (P f)] (B f) Gf Ef ltac:(apply holds_cons; split; [auto | apply holds_nil]))
        as [n' R1].
      simpl in R1. eexists. apply XCall; [reflexivity | exact R1 | reflexivity]. }
    split.
    + intros f0 Hf _. inversion Hf; subst. exact Hcall.
    + intros G c' G' He HG. simpl in He. unfold guard in He.
      destruct (proves pv G (pre (P f))) eqn:Hr; [| destruct pol]; inversion He; subst.
      * exact Hcall.
      * destruct Hcall as [n' R1]. eexists. eapply XSeq; [apply XAssert; auto | exact R1].
  - (* call whose guarantee fails: the elaborated body establishes it *)
    destruct IHexec as [_ IHb].
    assert (Hno : False).
    { destruct (verified_body pv pol P B f Hv) as [Gf [Ef [Hpost _]]].
      assert (HG0 : holds st [pre (P f)]) by (apply holds_cons; split; [auto | apply holds_nil]).
      destruct (IHb [pre (P f)] (B f) Gf Ef HG0) as [n' R1].
      destruct (elaborated_program_never_goes_wrong pv pol P B Hs Hv _ _ _ _ Ef st _ _ HG0 R1)
        as [_ Hd].
      pose proof (proves_sound pv Gf _ st' Hs Hpost (Hd st' eq_refl)). congruence. }
    contradiction.
  - (* call that stops *)
    destruct IHexec as [_ IHb].
    assert (Hcall : exists n', exec (target P B) (SCall f) st (trapped o) n').
    { destruct (verified_body pv pol P B f Hv) as [Gf [Ef _]].
      destruct (IHb [pre (P f)] (B f) Gf Ef ltac:(apply holds_cons; split; [auto | apply holds_nil]))
        as [n' R1].
      eexists. apply XCallStop; [reflexivity | exact R1 | apply stops_trapped; auto]. }
    split.
    + intros f0 Hf _. inversion Hf; subst. exact Hcall.
    + intros G c' G' He HG. simpl in He. unfold guard in He.
      destruct (proves pv G (pre (P f))) eqn:Hr; [| destruct pol]; inversion He; subst.
      * exact Hcall.
      * destruct Hcall as [n' R1]. eexists. eapply XSeq; [apply XAssert; auto | exact R1].
Qed.

(**md
**Elaboration changes no run of the program, except to trap where the source would go wrong.**

A check that is inserted never fires on a run the source survives, and a check that is removed
never would have fired. The emitted program is therefore the source program with its undefined
behaviour replaced by a defined trap, at the cost of one check at each requirement the prover
could not settle.

- [pv:] the prover, which must be sound.
- [pol:] what was done with unsettled requirements.
- [P:] the source program.
- [B:] its elaborated bodies.
*)
Theorem elaboration_only_turns_wrong_into_trap (pv : prover) (pol : policy) (P : program)
  (B : nat -> stmt) :
  sound pv -> verified pv pol P B ->
  forall c c' G G', elab pv pol P G c = Some (c', G') ->
  forall st o n, holds st G -> exec P c st o n ->
  exists n', exec (target P B) c' st (trapped o) n'.
Proof.
  intros Hs Hv c c' G G' He st o n HG H.
  apply (proj2 (refinement pv pol P B Hs Hv c st o n H) G c' G' He HG).
Qed.

(**md ## A better prover never costs more

The facts the elaborator keeps depend on the program and not on the prover: a requirement becomes
a fact after its operation whether it was proved or checked. A stronger prover therefore sees the
same facts at every point, settles at least the same obligations, and emits a subset of the
checks.
*)

Lemma elab_monotone (pv1 pv2 : prover) (pol : policy) (P : program) :
  stronger pv2 pv1 ->
  forall c G c1 G', elab pv1 pol P G c = Some (c1, G') ->
  exists c2, elab pv2 pol P G c = Some (c2, G') /\ (checks c2 <= checks c1)%nat.
Proof.
  intros Hst. induction c; intros G e1 G' He; simpl in He |- *.
  - inversion He; subst. eexists; split; [reflexivity | simpl; lia].
  - inversion He; subst. eexists; split; [reflexivity | simpl; lia].
  - unfold guard in *. destruct (proves pv1 G r) eqn:E1.
    + rewrite (proves_stronger pv1 pv2 G r Hst E1). inversion He; subst.
      eexists; split; [reflexivity | simpl; lia].
    + destruct (proves pv2 G r) eqn:E2; destruct pol; inversion He; subst;
        eexists; (split; [reflexivity | simpl; lia]).
  - destruct (elab pv1 pol P G c1) as [[a1 G1] |] eqn:E1; [| discriminate].
    destruct (elab pv1 pol P G1 c2) as [[b1 G2] |] eqn:E2; [| discriminate].
    inversion He; subst.
    destruct (IHc1 G a1 G1 E1) as [a2 [Ea Ca]]. destruct (IHc2 G1 b1 G' E2) as [b2 [Eb Cb]].
    rewrite Ea, Eb. eexists; split; [reflexivity | simpl; lia].
  - destruct (elab pv1 pol P (b :: G) c1) as [[a1 G1] |] eqn:E1; [| discriminate].
    destruct (elab pv1 pol P (BNot b :: G) c2) as [[b1 G2] |] eqn:E2; [| discriminate].
    inversion He; subst.
    destruct (IHc1 _ a1 G1 E1) as [a2 [Ea Ca]]. destruct (IHc2 _ b1 G2 E2) as [b2 [Eb Cb]].
    rewrite Ea, Eb. eexists; split; [reflexivity | simpl; lia].
  - destruct (proves pv1 G inv) eqn:Hi; [| discriminate].
    destruct (elab pv1 pol P (b :: inv :: loop_frame P inv c G) c) as [[a1 G1] |] eqn:E;
      [| discriminate].
    destruct (proves pv1 G1 inv) eqn:Hi1; [| discriminate].
    inversion He; subst.
    destruct (IHc _ a1 G1 E) as [a2 [Ea Ca]].
    rewrite (proves_stronger pv1 pv2 G inv Hst Hi), Ea, (proves_stronger pv1 pv2 G1 inv Hst Hi1).
    eexists; split; [reflexivity | simpl; lia].
  - destruct (proves pv1 G b) eqn:E1; [| discriminate].
    rewrite (proves_stronger pv1 pv2 G b Hst E1). inversion He; subst.
    eexists; split; [reflexivity | simpl; lia].
  - destruct (proves pv1 G b) eqn:E1.
    + rewrite (proves_stronger pv1 pv2 G b Hst E1). inversion He; subst.
      eexists; split; [reflexivity | simpl; lia].
    + destruct (proves pv2 G b); inversion He; subst;
        eexists; (split; [reflexivity | simpl; lia]).
  - unfold guard in *. destruct (proves pv1 G (pre (P f))) eqn:E1.
    + rewrite (proves_stronger pv1 pv2 G _ Hst E1). inversion He; subst.
      eexists; split; [reflexivity | simpl; lia].
    + destruct (proves pv2 G (pre (P f))) eqn:E2; destruct pol; inversion He; subst;
        eexists; (split; [reflexivity | simpl; lia]).
Qed.

(**md
**A stronger prover never makes the emitted program larger.**

Whatever one prover accepts, a stronger one accepts with the same facts, and the statement it
emits has no more checks. Strengthening the prover is the one change that can only save emitted
storage. Its price is paid in the compiler, as [Discharge](Clef.RFC0004.Discharge.html) measures.

- [pv1:] the weaker prover.
- [pv2:] the stronger prover.
- [pol:] the policy, the same for both.
- [P:] the program.
*)
Theorem stronger_prover_emits_fewer_checks (pv1 pv2 : prover) (pol : policy) (P : program) :
  stronger pv2 pv1 ->
  forall c G c1 G', elab pv1 pol P G c = Some (c1, G') ->
  exists c2, elab pv2 pol P G c = Some (c2, G') /\ (checks c2 <= checks c1)%nat.
Proof. apply elab_monotone. Qed.

Lemma verified_stronger (pv1 pv2 : prover) (pol : policy) (P : program) (B1 : nat -> stmt) :
  stronger pv2 pv1 -> verified pv1 pol P B1 ->
  exists B2, verified pv2 pol P B2 /\ forall f, (checks (B2 f) <= checks (B1 f))%nat.
Proof.
  intros Hst Hv.
  exists (fun f => match elab_fun pv2 pol P f with Some c => c | None => SSkip end).
  assert (forall f, exists c2, elab_fun pv2 pol P f = Some c2 /\ (checks c2 <= checks (B1 f))%nat)
    as Hall.
  { intros f. destruct (verified_body pv1 pol P B1 f Hv) as [Gf [Ef [Hpost Hsub]]].
    destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ Ef) as [c2 [E2 C2]].
    exists c2. split; auto. unfold elab_fun. rewrite E2.
    rewrite (proves_stronger pv1 pv2 Gf _ Hst Hpost), Hsub. reflexivity. }
  split.
  - intros f. destruct (Hall f) as [c2 [E _]]. rewrite E. auto.
  - intros f. destruct (Hall f) as [c2 [E C]]. rewrite E. auto.
Qed.

Lemma fewer_checks_run (pv1 pv2 : prover) (pol : policy) (P : program) (B1 B2 : nat -> stmt) :
  sound pv1 -> sound pv2 -> stronger pv2 pv1 -> verified pv1 pol P B1 -> verified pv2 pol P B2 ->
  forall c1 st o n1, exec (target P B1) c1 st o n1 ->
    (forall f, c1 = SCall f -> beval st (pre (P f)) = true ->
       exists n2, (n2 <= n1)%nat /\ exec (target P B2) (SCall f) st o n2) /\
    (forall c G c2 G', elab pv1 pol P G c = Some (c1, G') -> elab pv2 pol P G c = Some (c2, G') ->
       holds st G -> exists n2, (n2 <= n1)%nat /\ exec (target P B2) c2 st o n2).
Proof.
  intros Hs1 Hs2 Hst Hv1 Hv2.
  pose proof (target_framed pv1 pol P B1 Hv1) as HF1.
  intros c1 st o n1 H. induction H.
  - split; [intros f Hf; discriminate |].
    intros c G e2 G' He1 He2 HG.
    apply inv_skip in He1 as [[-> ->] | [b [[-> | ->] [Hb ->]]]]; simpl in He2.
    + inversion He2; subst. exists 0%nat. split; [lia | apply XSkip].
    + rewrite (proves_stronger pv1 pv2 G b Hst Hb) in He2. inversion He2; subst.
      exists 0%nat. split; [lia | apply XSkip].
    + rewrite (proves_stronger pv1 pv2 G b Hst Hb) in He2. inversion He2; subst.
      exists 0%nat. split; [lia | apply XSkip].
  - split; [intros f Hf; discriminate |].
    intros c G e2 G' He1 He2 HG. apply inv_assign in He1 as [-> ->]. simpl in He2.
    inversion He2; subst. exists 0%nat. split; [lia | apply XAssign].
  - split; [intros f Hf; discriminate |].
    intros c G e2 G' He1 He2 HG. apply inv_prim in He1 as [-> [Hr ->]].
    simpl in He2. unfold guard in He2. rewrite (proves_stronger pv1 pv2 G r Hst Hr) in He2.
    inversion He2; subst. exists 0%nat. split; [lia | apply XPrim; auto].
  - split; [intros f Hf; discriminate |].
    intros c G e2 G' He1 He2 HG. apply inv_prim in He1 as [-> [Hr ->]].
    pose proof (proves_sound pv1 G r st Hs1 Hr HG). congruence.
  - (* sequence *)
    split; [intros f Hf; discriminate |].
    destruct IHexec1 as [_ IH1]. destruct IHexec2 as [IH2c IH2].
    intros c G e2 G' He1 He2 HG.
    apply inv_seq in He1 as [[c1s [c2s [G1 [-> [E1 E2]]]]]
                            | [[x [r [a [-> [Hpol [Hr [-> [-> ->]]]]]]]]
                            | [f [-> [Hpol [Hr [-> [-> ->]]]]]]]].
    + destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ E1) as [a2 [Ea _]].
      destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ E2) as [b2 [Eb _]].
      simpl in He2. rewrite Ea, Eb in He2. inversion He2; subst.
      destruct (IH1 c1s G a2 G1 E1 Ea HG) as [m1 [Hm1 R1]].
      destruct (elaborated_program_never_goes_wrong pv1 pol P B1 Hs1 Hv1 _ _ _ _ E1 st _ _ HG H)
        as [_ Hd].
      destruct (IH2 c2s G1 b2 G' E2 Eb (Hd st1 eq_refl)) as [m2 [Hm2 R2]].
      exists (m1 + m2)%nat. split; [lia | eapply XSeq; eauto].
    + match goal with H : exec _ (SAssert _) _ _ _ |- _ => inversion H; subst; clear H end.
      match goal with H : exec _ (SPrim _ _ _) _ _ _ |- _ => inversion H; subst; clear H end;
        [| congruence].
      simpl in He2. unfold guard in He2. destruct (proves pv2 G r); inversion He2; subst.
      * exists 0%nat. split; [lia | apply XPrim; auto].
      * exists (1 + 0)%nat. split; [lia |]. eapply XSeq; [apply XAssert; auto | apply XPrim; auto].
    + match goal with H : exec _ (SAssert _) _ _ _ |- _ => inversion H; subst; clear H end.
      destruct (IH2c f eq_refl ltac:(assumption)) as [m [Hm R]].
      simpl in He2. unfold guard in He2. destruct (proves pv2 G (pre (P f))); inversion He2; subst.
      * exists m. split; [lia | exact R].
      * exists (1 + m)%nat. split; [lia |]. eapply XSeq; [apply XAssert; auto | exact R].
  - (* sequence that stops *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IH1].
    intros c G e2 G' He1 He2 HG.
    apply inv_seq in He1 as [[c1s [c2s [G1 [-> [E1 E2]]]]]
                            | [[x [r [a [-> [Hpol [Hr [-> [-> ->]]]]]]]]
                            | [f [-> [Hpol [Hr [-> [-> ->]]]]]]]].
    + destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ E1) as [a2 [Ea _]].
      destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ E2) as [b2 [Eb _]].
      simpl in He2. rewrite Ea, Eb in He2. inversion He2; subst.
      destruct (IH1 c1s G a2 G1 E1 Ea HG) as [m [Hm R]].
      exists m. split; [lia | apply XSeqStop; auto].
    + match goal with H : exec _ (SAssert _) _ _ _ |- _ => inversion H; subst; clear H end;
        simpl in *; try contradiction.
      simpl in He2. unfold guard in He2. destruct (proves pv2 G r) eqn:E2.
      * pose proof (proves_sound pv2 G r st Hs2 E2 HG). congruence.
      * inversion He2; subst. exists 1%nat. split; [lia |].
        apply XSeqStop; [apply XAssertTrap; auto | simpl; auto].
    + match goal with H : exec _ (SAssert _) _ _ _ |- _ => inversion H; subst; clear H end;
        simpl in *; try contradiction.
      simpl in He2. unfold guard in He2. destruct (proves pv2 G (pre (P f))) eqn:E2.
      * pose proof (proves_sound pv2 G _ st Hs2 E2 HG). congruence.
      * inversion He2; subst. exists 1%nat. split; [lia |].
        apply XSeqStop; [apply XAssertTrap; auto | simpl; auto].
  - (* if, then branch *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IH].
    intros c G e2 G' He1 He2 HG. apply inv_if in He1 as [c1s [c2s [G1 [G2 [-> [E1 [E2 ->]]]]]]].
    destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ E1) as [a2 [Ea _]].
    destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ E2) as [b2 [Eb _]].
    simpl in He2. rewrite Ea, Eb in He2. inversion He2; subst.
    destruct (IH c1s (b :: G) a2 G1 E1 Ea ltac:(apply holds_cons; auto)) as [m [Hm R]].
    exists m. split; [lia | apply XIfTrue; auto].
  - (* if, else branch *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IH].
    intros c G e2 G' He1 He2 HG. apply inv_if in He1 as [c1s [c2s [G1 [G2 [-> [E1 [E2 ->]]]]]]].
    destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ E1) as [a2 [Ea _]].
    destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ E2) as [b2 [Eb _]].
    simpl in He2. rewrite Ea, Eb in He2. inversion He2; subst.
    assert (holds st (BNot b :: G)) as HG2
      by (apply holds_cons; split; [simpl; apply negb_true_iff; assumption | auto]).
    destruct (IH c2s (BNot b :: G) b2 G2 E2 Eb HG2) as [m [Hm R]].
    exists m. split; [lia | apply XIfFalse; auto].
  - (* loop exit *)
    split; [intros f Hf; discriminate |].
    intros c' G e2 G' He1 He2 HG.
    apply inv_while in He1 as [c0 [G1 [-> [Hinv [E [Hinv1 ->]]]]]].
    destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ E) as [a2 [Ea _]].
    simpl in He2. rewrite (proves_stronger pv1 pv2 G inv Hst Hinv), Ea,
      (proves_stronger pv1 pv2 G1 inv Hst Hinv1) in He2.
    inversion He2; subst. exists 0%nat. split; [lia | apply XWhileEnd; auto].
  - (* loop iteration *)
    split; [intros f Hf; discriminate |].
    destruct IHexec1 as [_ IHb]. destruct IHexec2 as [_ IHw].
    intros c' G e2 G' He1 He2 HG. pose proof He1 as He10. pose proof He2 as He20.
    apply inv_while in He1 as [c0 [G1 [-> [Hinv [E [Hinv1 ->]]]]]].
    destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ E) as [a2 [Ea _]].
    simpl in He2. rewrite (proves_stronger pv1 pv2 G inv Hst Hinv), Ea,
      (proves_stronger pv1 pv2 G1 inv Hst Hinv1) in He2.
    inversion He2; subst.
    assert (Hb : holds st (b :: inv :: loop_frame P inv c0 G)).
    { apply holds_cons; split; auto. apply holds_cons; split.
      - apply (proves_sound pv1 G inv st Hs1 Hinv HG).
      - apply (holds_incl st G); [apply loop_frame_incl | auto]. }
    destruct (IHb c0 _ a2 G1 E Ea Hb) as [m1 [Hm1 R1]].
    destruct (elaborated_program_never_goes_wrong pv1 pol P B1 Hs1 Hv1 _ _ _ _ E st _ _ Hb ltac:(eassumption))
      as [_ Hd]. specialize (Hd st1 eq_refl).
    assert (HF2 : holds st1 (loop_frame P inv c0 G)).
    { apply (holds_after_body pv1 pol P B1 inv c0 c G _ G1 st st1 n1 HF1 E); [assumption |].
      apply (holds_incl st G); [apply loop_frame_incl | auto]. }
    assert (Hi1 : beval st1 inv = true) by (apply (proves_sound pv1 G1 inv st1 Hs1 Hinv1 Hd)).
    destruct (IHw (SWhile b inv c0) (inv :: loop_frame P inv c0 G) (SWhile b inv a2)
                (BNot b :: inv :: loop_frame P inv c0 G)
                (elab_while_reentry pv1 pol P G _ b inv c0 c He10)
                (elab_while_reentry pv2 pol P G _ b inv c0 a2 He20)
                ltac:(apply holds_cons; auto)) as [m2 [Hm2 R2]].
    exists (m1 + m2)%nat. split; [lia | eapply XWhileLoop; eauto].
  - (* loop body that stops *)
    split; [intros f Hf; discriminate |].
    destruct IHexec as [_ IHb].
    intros c' G e2 G' He1 He2 HG.
    apply inv_while in He1 as [c0 [G1 [-> [Hinv [E [Hinv1 ->]]]]]].
    destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ E) as [a2 [Ea _]].
    simpl in He2. rewrite (proves_stronger pv1 pv2 G inv Hst Hinv), Ea,
      (proves_stronger pv1 pv2 G1 inv Hst Hinv1) in He2.
    inversion He2; subst.
    assert (Hb : holds st (b :: inv :: loop_frame P inv c0 G)).
    { apply holds_cons; split; auto. apply holds_cons; split.
      - apply (proves_sound pv1 G inv st Hs1 Hinv HG).
      - apply (holds_incl st G); [apply loop_frame_incl | auto]. }
    destruct (IHb c0 _ a2 G1 E Ea Hb) as [m [Hm R]].
    exists m. split; [lia | apply XWhileStop; auto].
  - split; [intros f Hf; discriminate |].
    intros c G e2 G' He1. exfalso. apply (inv_prove pv1 pol P G c G' b He1).
  - split; [intros f Hf; discriminate |].
    intros c G e2 G' He1. exfalso. apply (inv_prove pv1 pol P G c G' b He1).
  - (* check that passes *)
    split; [intros f Hf; discriminate |].
    intros c G e2 G' He1 He2 HG. apply inv_assert in He1 as [-> [_ ->]].
    simpl in He2. destruct (proves pv2 G b); inversion He2; subst.
    + exists 0%nat. split; [lia | apply XSkip].
    + exists 1%nat. split; [lia | apply XAssert; auto].
  - (* check that traps *)
    split; [intros f Hf; discriminate |].
    intros c G e2 G' He1 He2 HG. apply inv_assert in He1 as [-> [_ ->]].
    simpl in He2. destruct (proves pv2 G b) eqn:E2.
    + pose proof (proves_sound pv2 G b st Hs2 E2 HG). congruence.
    + inversion He2; subst. exists 1%nat. split; [lia | apply XAssertTrap; auto].
  - exfalso. match goal with H : beval _ (pre (target _ _ _)) = false |- _ =>
      cbv [target pre] in H; simpl in H; discriminate end.
  - (* call *)
    destruct IHexec as [_ IHb].
    assert (Hcall : beval st (pre (P f)) = true ->
                    exists m, (m <= n)%nat /\ exec (target P B2) (SCall f) st (Done st') m).
    { intros Hp. destruct (verified_body pv1 pol P B1 f Hv1) as [Gf [Ef _]].
      destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ Ef) as [c2 [E2 _]].
      destruct (verified_body pv2 pol P B2 f Hv2) as [Gf2 [Ef2 _]].
      rewrite Ef2 in E2. inversion E2; subst.
      destruct (IHb (body (P f)) [pre (P f)] (B2 f) Gf Ef Ef2
                  ltac:(apply holds_cons; split; [auto | apply holds_nil])) as [m [Hm R]].
      exists m. split; [lia | apply XCall; [reflexivity | exact R | reflexivity]]. }
    split.
    + intros f0 Hf Hp. inversion Hf; subst. exact (Hcall Hp).
    + intros c G e2 G' He1 He2 HG. apply inv_call in He1 as [-> [Hpre ->]].
      simpl in He2. unfold guard in He2. rewrite (proves_stronger pv1 pv2 G _ Hst Hpre) in He2.
      inversion He2; subst. apply Hcall. apply (proves_sound pv1 G _ st Hs1 Hpre HG).
  - exfalso. match goal with H : beval _ (post (target _ _ _)) = false |- _ =>
      cbv [target post] in H; simpl in H; discriminate end.
  - (* call that stops *)
    destruct IHexec as [_ IHb].
    assert (Hcall : beval st (pre (P f)) = true ->
                    exists m, (m <= n)%nat /\ exec (target P B2) (SCall f) st o m).
    { intros Hp. destruct (verified_body pv1 pol P B1 f Hv1) as [Gf [Ef _]].
      destruct (elab_monotone pv1 pv2 pol P Hst _ _ _ _ Ef) as [c2 [E2 _]].
      destruct (verified_body pv2 pol P B2 f Hv2) as [Gf2 [Ef2 _]].
      rewrite Ef2 in E2. inversion E2; subst.
      destruct (IHb (body (P f)) [pre (P f)] (B2 f) Gf Ef Ef2
                  ltac:(apply holds_cons; split; [auto | apply holds_nil])) as [m [Hm R]].
      exists m. split; [lia | apply XCallStop; [reflexivity | exact R | auto]]. }
    split.
    + intros f0 Hf Hp. inversion Hf; subst. exact (Hcall Hp).
    + intros c G e2 G' He1 He2 HG. apply inv_call in He1 as [-> [Hpre ->]].
      simpl in He2. unfold guard in He2. rewrite (proves_stronger pv1 pv2 G _ Hst Hpre) in He2.
      inversion He2; subst. apply Hcall. apply (proves_sound pv1 G _ st Hs1 Hpre HG).
Qed.

(**md
**A stronger prover never makes a run execute more checks.**

Run for run, from the same state, the program emitted with the stronger prover ends the same way
and executes at most as many checks. A check removed inside a loop or a function body is saved on
every iteration and every call, so the saving in instructions can be far larger than the saving
in storage that `stronger_prover_emits_fewer_checks` counts.

- [pv1:] the weaker prover.
- [pv2:] the stronger prover.
- [pol:] the policy, the same for both.
- [P:] the program.
- [B1:] the bodies elaborated with the weaker prover.
- [B2:] the bodies elaborated with the stronger prover.
*)
Theorem stronger_prover_never_executes_more_checks (pv1 pv2 : prover) (pol : policy)
  (P : program) (B1 B2 : nat -> stmt) :
  sound pv1 -> sound pv2 -> stronger pv2 pv1 -> verified pv1 pol P B1 -> verified pv2 pol P B2 ->
  forall c G c1 c2 G', elab pv1 pol P G c = Some (c1, G') -> elab pv2 pol P G c = Some (c2, G') ->
  forall st o n1, holds st G -> exec (target P B1) c1 st o n1 ->
  exists n2, (n2 <= n1)%nat /\ exec (target P B2) c2 st o n2.
Proof.
  intros Hs1 Hs2 Hst Hv1 Hv2 c G c1 c2 G' He1 He2 st o n1 HG H.
  apply (proj2 (fewer_checks_run pv1 pv2 pol P B1 B2 Hs1 Hs2 Hst Hv1 Hv2 c1 st o n1 H)
           c G c2 G' He1 He2 HG).
Qed.

(**md ## The two policies

`Reject` emits no check the source did not contain, and refuses every program whose requirements
the prover cannot settle. `Check` accepts every such program and pays at most one check per
requirement site. Where `Reject` accepts a program, `Check` emits exactly the same one, so the
choice changes only which programs are accepted, never the cost of a program both accept.
*)

(** The number of requirement sites: primitive operations and calls. *)
Fixpoint sites (c : stmt) : nat :=
  match c with
  | SPrim _ _ _ | SCall _ => 1
  | SSeq c1 c2 | SIf _ c1 c2 => sites c1 + sites c2
  | SWhile _ _ c => sites c
  | _ => 0
  end.

(** Whether a statement contains an obligation that has no run-time form: `prove` or a loop
    invariant. *)
Fixpoint static_only (c : stmt) : bool :=
  match c with
  | SProve _ | SWhile _ _ _ => true
  | SSeq c1 c2 | SIf _ c1 c2 => static_only c1 || static_only c2
  | _ => false
  end.

(**md
**Where rejecting accepts a program, checking emits the same program.**

- [pv:] the prover.
- [P:] the program.
*)
Theorem check_agrees_with_reject (pv : prover) (P : program) :
  forall c G c' G', elab pv Reject P G c = Some (c', G') -> elab pv Check P G c = Some (c', G').
Proof.
  induction c; intros G c' G' He; simpl in He |- *; unfold guard in *.
  - exact He.
  - exact He.
  - destruct (proves pv G r); [exact He | discriminate].
  - destruct (elab pv Reject P G c1) as [[a G1] |] eqn:E1; [| discriminate].
    destruct (elab pv Reject P G1 c2) as [[b G2] |] eqn:E2; [| discriminate].
    rewrite (IHc1 _ _ _ E1), (IHc2 _ _ _ E2). exact He.
  - destruct (elab pv Reject P (b :: G) c1) as [[a G1] |] eqn:E1; [| discriminate].
    destruct (elab pv Reject P (BNot b :: G) c2) as [[d G2] |] eqn:E2; [| discriminate].
    rewrite (IHc1 _ _ _ E1), (IHc2 _ _ _ E2). exact He.
  - destruct (proves pv G inv); [| discriminate].
    destruct (elab pv Reject P (b :: inv :: loop_frame P inv c G) c) as [[a G1] |] eqn:E;
      [| discriminate].
    rewrite (IHc _ _ _ E). exact He.
  - exact He.
  - exact He.
  - destruct (proves pv G (pre (P f))); [exact He | discriminate].
Qed.

(**md
**Rejecting adds no check to the emitted program.**

Every check the emitted program contains was written as `assert` in the source. The price is in
programs refused, which the programmer must then guard or annotate.

- [pv:] the prover.
- [P:] the program.
*)
Theorem reject_adds_no_checks (pv : prover) (P : program) :
  forall c G c' G', elab pv Reject P G c = Some (c', G') -> (checks c' <= checks c)%nat.
Proof.
  induction c; intros G c' G' He; simpl in He; unfold guard in He.
  - inversion He; subst; simpl; lia.
  - inversion He; subst; simpl; lia.
  - destruct (proves pv G r); inversion He; subst; simpl; lia.
  - destruct (elab pv Reject P G c1) as [[a G1] |] eqn:E1; [| discriminate].
    destruct (elab pv Reject P G1 c2) as [[b G2] |] eqn:E2; [| discriminate].
    inversion He; subst. simpl.
    pose proof (IHc1 _ _ _ E1). pose proof (IHc2 _ _ _ E2). lia.
  - destruct (elab pv Reject P (b :: G) c1) as [[a G1] |] eqn:E1; [| discriminate].
    destruct (elab pv Reject P (BNot b :: G) c2) as [[d G2] |] eqn:E2; [| discriminate].
    inversion He; subst. simpl.
    pose proof (IHc1 _ _ _ E1). pose proof (IHc2 _ _ _ E2). lia.
  - destruct (proves pv G inv); [| discriminate].
    destruct (elab pv Reject P (b :: inv :: loop_frame P inv c G) c) as [[a G1] |] eqn:E;
      [| discriminate].
    destruct (proves pv G1 inv); inversion He; subst. simpl. apply (IHc _ _ _ E).
  - destruct (proves pv G b); inversion He; subst; simpl; lia.
  - destruct (proves pv G b); inversion He; subst; simpl; lia.
  - destruct (proves pv G (pre (P f))); inversion He; subst; simpl; lia.
Qed.

(**md
**Checking accepts every program without static-only obligations, at one check per site at most.**

Under `Check` a program with no `prove` and no loop is always accepted, and its emitted form has
at most one check per primitive operation or call beyond the checks it was written with.

- [pv:] the prover.
- [P:] the program.
*)
Theorem check_policy_cost_bound (pv : prover) (P : program) :
  forall c G, static_only c = false ->
  exists c' G', elab pv Check P G c = Some (c', G') /\ (checks c' <= checks c + sites c)%nat.
Proof.
  induction c; intros G Hst; simpl in Hst |- *; unfold guard; try discriminate.
  - eexists; eexists; split; [reflexivity | simpl; lia].
  - eexists; eexists; split; [reflexivity | simpl; lia].
  - destruct (proves pv G r); eexists; eexists; split; try reflexivity; simpl; lia.
  - apply orb_false_iff in Hst as [H1 H2].
    destruct (IHc1 G H1) as [a [G1 [E1 C1]]]. rewrite E1.
    destruct (IHc2 G1 H2) as [b [G2 [E2 C2]]]. rewrite E2.
    eexists; eexists; split; [reflexivity | simpl; lia].
  - apply orb_false_iff in Hst as [H1 H2].
    destruct (IHc1 (b :: G) H1) as [a [G1 [E1 C1]]]. rewrite E1.
    destruct (IHc2 (BNot b :: G) H2) as [d [G2 [E2 C2]]]. rewrite E2.
    eexists; eexists; split; [reflexivity | simpl; lia].
  - destruct (proves pv G b); eexists; eexists; split; try reflexivity; simpl; lia.
  - destruct (proves pv G (pre (P f))); eexists; eexists; split; try reflexivity; simpl; lia.
Qed.

(**md ## Worked examples

The conversation asked whether a declared requirement is cheaper than a validation function that
must run and cannot be erased when the argument is a constant. The examples below answer it in the
model. They use a prover that knows only constants: it substitutes every fact of the form
`x = n` into the obligation and evaluates the result when no variable is left. That is the first
stage of the cascade in [Discharge](Clef.RFC0004.Discharge.html), and it needs no solver.

```fsharp
let getAt (v: Vector<5, int>) index =
    require (0 <= index && index < 5)       // declared: erased
    v[index]

let getAtChecked (v: Vector<5, int>) index =
    if not (0 <= index && index < 5) then failwith "index"   // validation: runs
    v[index]

getAt v 3          // settled by evaluation at the call: no check
getAtChecked v 3   // the check is inside the shared body: it runs on every call
```
*)

(** The constant a fact gives, when it is `x = n` for a literal `n`. *)
Definition const_of (g : bexp) : option (var * Z) :=
  match g with
  | BEq (AVar x) (ANum n) => Some (x, n)
  | _ => None
  end.

(** Every constant the facts give. *)
Fixpoint consts (G : list bexp) : list (var * Z) :=
  match G with
  | [] => []
  | g :: G' => match const_of g with Some p => p :: consts G' | None => consts G' end
  end.

(** An obligation with the given constants put in place of their variables. *)
Fixpoint subst_consts (s : list (var * Z)) (b : bexp) : bexp :=
  match s with
  | [] => b
  | (x, n) :: s' => bsubst x (ANum n) (subst_consts s' b)
  end.

(** Constant folding as a prover: accept an obligation that becomes a true closed expression once
    the known constants are put in. *)
Definition fold_prover : prover :=
  fun G b => let b' := subst_consts (consts G) b in closed b' && beval (fun _ => 0) b'.

Lemma const_of_sound (g : bexp) (x : var) (n : Z) (st : state) :
  const_of g = Some (x, n) -> beval st g = true -> st x = n.
Proof.
  destruct g; simpl; try discriminate.
  destruct a; try discriminate. destruct b; try discriminate.
  intros E H. inversion E; subst. apply Z.eqb_eq in H. exact H.
Qed.

Lemma consts_hold (st : state) (G : list bexp) :
  holds st G -> forall x n, In (x, n) (consts G) -> st x = n.
Proof.
  induction G as [| g G IH]; simpl; intros H x n Hin; [contradiction |].
  apply holds_cons in H as [Hg HG].
  destruct (const_of g) as [[y m] |] eqn:E.
  - destruct Hin as [Hp | Hin].
    + inversion Hp; subst. apply (const_of_sound g x n st E Hg).
    + apply IH; auto.
  - apply IH; auto.
Qed.

Lemma subst_consts_correct (st : state) (s : list (var * Z)) (b : bexp) :
  (forall x n, In (x, n) s -> st x = n) -> beval st (subst_consts s b) = beval st b.
Proof.
  induction s as [| [x n] s IH]; simpl; intros H; auto.
  rewrite bsubst_correct. simpl.
  rewrite <- (IH (fun y m Hy => H y m (or_intror Hy))).
  apply beval_agree. intros y _. unfold update.
  destruct (Nat.eqb y x) eqn:E; auto. apply Nat.eqb_eq in E. subst.
  symmetry. apply H. left. reflexivity.
Qed.

(**md
**Constant folding is a sound prover.**
*)
Theorem fold_prover_sound : sound fold_prover.
Proof.
  intros G b st H HG. unfold fold_prover in H. apply andb_true_iff in H as [Hc He].
  rewrite <- (subst_consts_correct st (consts G) b (consts_hold st G HG)).
  rewrite (closed_beval _ st (fun _ => 0) Hc). exact He.
Qed.

(** The index, and the variable that receives the element. *)
Definition idx : var := 0%nat.
Definition out : var := 1%nat.

(** The requirement of reading a vector of five elements at the index. *)
Definition in_bounds : bexp := BAnd (BLe (ANum 0) (AVar idx)) (BLt (AVar idx) (ANum 5)).

(** The read itself: a primitive operation that requires [in_bounds]. *)
Definition read : stmt := SPrim out in_bounds (ANum 0).

(** `getAt` with a declared requirement. *)
Definition getAt : fdecl := Fdecl read in_bounds BTrue [out].

(** `getAt` with a validation function: an executable check at the start of its body. *)
Definition getAtChecked : fdecl := Fdecl (SSeq (SAssert in_bounds) read) BTrue BTrue [out].

Definition with_require : program := fun _ => getAt.
Definition with_validation : program := fun _ => getAtChecked.

(** A call with a constant argument. *)
Definition call_with (k : Z) : stmt := SSeq (SAssign idx (ANum k)) (SCall 0).

Lemma with_require_verified : verified fold_prover Check with_require (fun _ => read).
Proof. intros f. vm_compute. reflexivity. Qed.

Lemma with_validation_verified :
  verified fold_prover Check with_validation (fun _ => SSeq (SAssert in_bounds) read).
Proof. intros f. vm_compute. reflexivity. Qed.

Lemma call_target (P : program) (B : nat -> stmt) (f : nat) (st : state) (o : outcome) (n : nat) :
  exec (target P B) (SCall f) st o n -> exec (target P B) (B f) st o n.
Proof.
  intros H. inversion H; subst; auto; simpl in *; discriminate.
Qed.

Lemma seq_count (P : program) (c1 c2 : stmt) (st : state) (o : outcome) (n k1 k2 : nat) :
  exec P (SSeq c1 c2) st o n ->
  (forall st o n, exec P c1 st o n -> n = k1 /\ exists st', o = Done st') ->
  (forall st o n, exec P c2 st o n -> n = k2) ->
  n = (k1 + k2)%nat.
Proof.
  intros H H1 H2. inversion H; subst.
  - match goal with Ha : exec _ c1 _ (Done _) _, Hb : exec _ c2 _ _ _ |- _ =>
      destruct (H1 _ _ _ Ha) as [-> _]; rewrite (H2 _ _ _ Hb); reflexivity end.
  - match goal with Ha : exec _ c1 _ _ _, Hs : stops _ |- _ =>
      destruct (H1 _ _ _ Ha) as [_ [st' ->]]; simpl in Hs; contradiction end.
Qed.

Lemma assign_count (P : program) (x : var) (a : aexp) (st : state) (o : outcome) (n : nat) :
  exec P (SAssign x a) st o n -> n = 0%nat /\ exists st', o = Done st'.
Proof. intros H. inversion H; subst. split; eauto. Qed.

Lemma checked_read_count (P : program) (st : state) (o : outcome) (n : nat) :
  exec P (SSeq (SAssert in_bounds) read) st o n -> n = 1%nat.
Proof.
  intros H. inversion H; subst.
  - match goal with H : exec _ (SAssert _) _ _ _ |- _ => inversion H; subst end.
    match goal with H : exec _ read _ _ _ |- _ => inversion H; subst end; reflexivity.
  - match goal with H : exec _ (SAssert _) _ _ _ |- _ => inversion H; subst end;
      [simpl in *; contradiction | reflexivity].
Qed.

(**md
**A declared requirement costs no check at a call with a constant argument.**

The call `getAt v 3` is settled at compile time by evaluating `0 <= 3 && 3 < 5`. The emitted call
is the call itself, the emitted body has no check, and no run executes a check or goes wrong.
*)
Theorem declared_requirement_costs_nothing_at_a_constant_call :
  elab fold_prover Check with_require [] (call_with 3) =
    Some (call_with 3, [BTrue; BEq (AVar idx) (ANum 3)]) /\
  forall st o n, exec (target with_require (fun _ => read)) (call_with 3) st o n ->
    n = 0%nat /\ o <> Wrong.
Proof.
  split; [vm_compute; reflexivity |].
  intros st o n H. split.
  - apply (no_checks_none_run (target with_require (fun _ => read)) (call_with 3) st o n);
      [intros f; reflexivity | reflexivity | exact H].
  - assert (E : elab fold_prover Check with_require [] (call_with 3) =
                  Some (call_with 3, [BTrue; BEq (AVar idx) (ANum 3)])) by (vm_compute; reflexivity).
    apply (elaborated_program_never_goes_wrong fold_prover Check with_require (fun _ => read)
             fold_prover_sound with_require_verified _ _ _ _ E st o n (holds_nil st) H).
Qed.

(**md
**A validation function costs a check on every call, constant argument or not.**

The same call to `getAtChecked` is elaborated to itself, and so is the body: inside the shared
body nothing is known about the index, so its check stays. Every run executes it. Removing it
would need a copy of the body per call site, specialised to the argument, which is storage paid
to recover what `require` gets for nothing.
*)
Theorem validation_function_checks_every_call :
  elab fold_prover Check with_validation [] (call_with 3) =
    Some (call_with 3, [BTrue; BEq (AVar idx) (ANum 3)]) /\
  forall st o n,
    exec (target with_validation (fun _ => SSeq (SAssert in_bounds) read)) (call_with 3) st o n ->
    n = 1%nat.
Proof.
  split; [vm_compute; reflexivity |].
  intros st o n H. unfold call_with in H.
  apply (seq_count _ _ _ st o n 0%nat 1%nat H).
  - intros st0 o0 n0 H0. apply (assign_count _ _ _ _ _ _ H0).
  - intros st0 o0 n0 H0. apply call_target in H0. apply (checked_read_count _ _ _ _ H0).
Qed.

(**md
**A constant argument outside the requirement is refused, or trapped where the policy checks.**

`getAt v 7` evaluates its requirement to false. Under `Reject` the program is refused at compile
time. Under `Check` a check is emitted at the call, and it traps. [Discharge](Clef.RFC0004.Discharge.html)
shows the refutation is exact: such a call goes wrong on every run that reaches it, so a
diagnostic is never a false alarm.
*)
Theorem out_of_range_constant_is_refused :
  elab fold_prover Reject with_require [] (call_with 7) = None /\
  elab fold_prover Check with_require [] (call_with 7) =
    Some (SSeq (SAssign idx (ANum 7)) (SSeq (SAssert in_bounds) (SCall 0)),
          [BTrue; BEq (AVar idx) (ANum 7)]).
Proof. split; vm_compute; reflexivity. Qed.

(**md
**A guard in the caller settles the requirement with no check.**

`if 0 <= i && i < 5 then getAt v i` emits the branch the programmer wrote and nothing else: the
guard is a fact in the branch. The same caller of `getAtChecked` would test the condition twice,
once in its guard and once in the body.
*)
Theorem guard_settles_the_requirement :
  elab fold_prover Check with_require [] (SIf in_bounds (SCall 0) SSkip) =
    Some (SIf in_bounds (SCall 0) SSkip, []) /\
  checks (SIf in_bounds (SCall 0) SSkip) = 0%nat.
Proof. split; vm_compute; reflexivity. Qed.

(**md
**One executed check settles every later use of the same requirement.**

Where the index is not known, one `assert` at the top of the caller is kept, and both calls after
it are settled by the fact it leaves. The emitted program has one check for two reads. With the
validation function each read carries its own check, so two reads execute two.
*)
Theorem one_check_serves_later_uses :
  elab fold_prover Check with_require [] (SSeq (SAssert in_bounds) (SSeq (SCall 0) (SCall 0))) =
    Some (SSeq (SAssert in_bounds) (SSeq (SCall 0) (SCall 0)), [BTrue; BTrue; in_bounds]) /\
  forall st o n,
    exec (target with_validation (fun _ => SSeq (SAssert in_bounds) read))
         (SSeq (SCall 0) (SCall 0)) st o n ->
    forall st', o = Done st' -> n = 2%nat.
Proof.
  split; [vm_compute; reflexivity |].
  intros st o n H st' ->.
  inversion H; subst.
  - match goal with H : exec _ (SCall 0) st (Done _) _ |- _ =>
      apply call_target in H; apply checked_read_count in H; subst end.
    match goal with H : exec _ (SCall 0) _ (Done st') _ |- _ =>
      apply call_target in H; apply checked_read_count in H; subst end.
    reflexivity.
  - simpl in *. contradiction.
Qed.

(** A function that writes the result variable only, and one that writes the index. *)
Definition touch_out : fdecl := Fdecl (SAssign out (ANum 9)) BTrue BTrue [out].
Definition touch_idx : fdecl := Fdecl (SAssign idx (ANum 9)) BTrue BTrue [idx].

Definition framed_program : program :=
  fun f => match f with 0%nat => getAt | 1%nat => touch_out | _ => touch_idx end.

(**md
**A `modifies` clause that leaves a variable out keeps the facts about it, and the checks they settle.**

After `assert in_bounds`, a call to a function that may write only the result keeps the fact, and
the next `getAt` needs no check. A call to a function that may write the index forgets it, and
the next `getAt` needs a check of its own. A function with no `modifies` clause has to be treated
as the second kind. Frame information is storage in the compiler that buys back checks.
*)
Theorem modifies_clause_saves_a_check :
  option_map (fun r => checks (fst r))
    (elab fold_prover Check framed_program [] (SSeq (SAssert in_bounds) (SSeq (SCall 1) (SCall 0))))
    = Some 1%nat /\
  option_map (fun r => checks (fst r))
    (elab fold_prover Check framed_program [] (SSeq (SAssert in_bounds) (SSeq (SCall 2) (SCall 0))))
    = Some 2%nat.
Proof. split; vm_compute; reflexivity. Qed.
