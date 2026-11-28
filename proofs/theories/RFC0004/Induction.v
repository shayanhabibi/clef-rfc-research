From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From Clef Require Import RFC0004.Language.
Open Scope Z_scope.

(**md # Induction

A loop or a recursive function runs a number of times the compiler does not know. A fact about
every iteration cannot be checked by following the iterations, because there may be any number
of them. This module models the two declarations that let the compiler reason about all of them
at once, and weighs the RFC's decisions about them:

- a loop carries an `invariant`, which the compiler checks with three obligations whatever the
  number of iterations, and which has no run-time form;
- a recursive function that is used inside a contract, or as a lemma in a proof, carries a
  `decreases` measure. Ordinary code, such as an event loop, does not need one.

```fsharp
let mutable i = 0
while i < n do
    invariant (i <= n)
    i <- i + 1
// after the loop: i = n
```

The alternative to an invariant is to follow the loop for a bounded number of iterations. That
costs compiler work and storage linear in the bound, and `bounded_unrolling_falsified` shows that
no bound settles even the loop above.
*)

(**md ## Two helpers for building runs *)

Lemma xseq (P : program) (st st1 : state) (o : outcome) (c1 c2 : stmt) (n1 n2 n : nat) :
  exec P c1 st (Done st1) n1 -> exec P c2 st1 o n2 -> n = (n1 + n2)%nat ->
  exec P (SSeq c1 c2) st o n.
Proof. intros H1 H2 ->. eapply XSeq; eauto. Qed.

Lemma xwhile (P : program) (st st1 : state) (o : outcome) (b inv : bexp) (c : stmt)
    (n1 n2 n : nat) :
  beval st b = true -> exec P c st (Done st1) n1 -> exec P (SWhile b inv c) st1 o n2 ->
  n = (n1 + n2)%nat -> exec P (SWhile b inv c) st o n.
Proof. intros Hb H1 H2 ->. eapply XWhileLoop; eauto. Qed.

(**md ## Loop invariants

An invariant is a fact that holds before the loop and is preserved by one run of the body from a
state where the loop's test is true. The compiler checks three obligations:

1. **Initialisation.** What holds before the loop implies the invariant.
2. **Preservation.** One run of the body from a state where the invariant and the test hold ends
   in a state where the invariant holds.
3. **Exit.** The invariant and the negated test imply what is wanted after the loop.

Each obligation is about one iteration at most. None mentions how many iterations there are.
*)

(** Every run of a loop that ends normally, from a state where a preserved invariant holds, ends
    where the invariant holds and the test is false. *)
Lemma invariant_holds_at_exit (P : program) (b inv : bexp) (c : stmt) :
  (forall st st' n, beval st inv = true -> beval st b = true -> exec P c st (Done st') n ->
     beval st' inv = true) ->
  forall st o n, exec P (SWhile b inv c) st o n ->
  forall st', o = Done st' -> beval st inv = true ->
  beval st' inv = true /\ beval st' b = false.
Proof.
  intros Hpres st o n H. remember (SWhile b inv c) as w eqn:Ew.
  induction H as [| | | | | | | | st0 b0 inv0 c0 Hb
                  | st0 st1 o0 b0 inv0 c0 n1 n2 Hb Hc _ Hw IH
                  | st0 o0 b0 inv0 c0 n0 Hb Hc _ Hs | | | | | | | |];
    try discriminate Ew; injection Ew as -> -> ->; intros st'' Ho Hinv.
  - injection Ho as <-. auto.
  - apply (IH eq_refl st'' Ho). apply (Hpres st0 st1 n1 Hinv Hb Hc).
  - subst o0. contradiction.
Qed.

(**md
**A loop invariant is checked by three obligations, for any number of iterations.**

If the invariant follows from what holds before the loop, is preserved by the body, and with the
negated test implies what is wanted, then every run of the loop that ends normally ends where
what is wanted holds. The compiler's work is three obligations and its storage is the invariant,
whether the loop runs once or a million times. The invariant is a declaration: the semantics of
`SWhile` never reads it, so it costs nothing in emitted instructions or emitted storage.

- [p:] what holds before the loop.
- [q:] what is wanted after it.
- [b:] the loop's test.
- [inv:] the declared invariant.
- [c:] the body.
*)
Theorem invariant_rule_sound (P : program) (p q b inv : bexp) (c : stmt) :
  (forall st, beval st p = true -> beval st inv = true) ->
  (forall st st' n, beval st inv = true -> beval st b = true -> exec P c st (Done st') n ->
     beval st' inv = true) ->
  (forall st, beval st inv = true -> beval st b = false -> beval st q = true) ->
  forall st st' n, beval st p = true -> exec P (SWhile b inv c) st (Done st') n ->
  beval st' q = true.
Proof.
  intros Hinit Hpres Hexit st st' n Hp H.
  destruct (invariant_holds_at_exit P b inv c Hpres st _ n H st' eq_refl (Hinit st Hp))
    as [Hinv Hb].
  apply Hexit; assumption.
Qed.

(**md
**A loop whose body is safe under its invariant never goes wrong.**

If the invariant is preserved and no run of the body from a state where the invariant and the
test hold goes wrong, no run of the loop from a state where the invariant holds goes wrong. Every
requirement inside the body is discharged once, under the invariant, and none needs a check.
*)
Theorem invariant_rule_safe (P : program) (b inv : bexp) (c : stmt) :
  (forall st st' n, beval st inv = true -> beval st b = true -> exec P c st (Done st') n ->
     beval st' inv = true) ->
  (forall st n, beval st inv = true -> beval st b = true -> ~ exec P c st Wrong n) ->
  forall st n, beval st inv = true -> ~ exec P (SWhile b inv c) st Wrong n.
Proof.
  intros Hpres Hsafe.
  assert (A : forall w st o n, exec P w st o n -> w = SWhile b inv c -> o = Wrong ->
                beval st inv = true -> False).
  { intros w st o n H.
    induction H as [| | | | | | | | st0 b0 inv0 c0 Hb
                    | st0 st1 o0 b0 inv0 c0 n1 n2 Hb Hc _ Hw IH
                    | st0 o0 b0 inv0 c0 n0 Hb Hc _ Hs | | | | | | | |];
      intros Ew Eo Hinv; try discriminate Ew; injection Ew as -> -> ->.
    - discriminate Eo.
    - apply (IH eq_refl Eo). apply (Hpres st0 st1 n1 Hinv Hb Hc).
    - subst o0. apply (Hsafe st0 n0 Hinv Hb Hc). }
  intros st n Hinv H. exact (A _ st Wrong n H eq_refl eq_refl Hinv).
Qed.

(**md ## A counting loop

The loop `while x0 < x1 do x0 := x0 + 1`, with the invariant `x0 <= x1`. It ends from every
state, after as many iterations as the start state's difference `x1 - x0`.
*)

(** The loop's test. *)
Definition count_test : bexp := BLt (AVar 0%nat) (AVar 1%nat).

(** The loop's invariant. *)
Definition count_inv : bexp := BLe (AVar 0%nat) (AVar 1%nat).

(** The loop's body. *)
Definition count_body : stmt := SAssign 0%nat (AAdd (AVar 0%nat) (ANum 1)).

(** The loop. *)
Definition count_loop : stmt := SWhile count_test count_inv count_body.

(**md
**An invariant settles the counting loop.**

From every state where `x0 <= x1`, every run of the counting loop that ends normally ends with
`x0 = x1`. The proof discharges the three obligations of `invariant_rule_sound`, each of which
is a fact about integers with no mention of the number of iterations. The compiler's work is
those three facts, whatever `x1 - x0` is when the loop starts.
*)
Theorem counting_loop_by_invariant (P : program) (st st' : state) (n : nat) :
  st 0%nat <= st 1%nat -> exec P count_loop st (Done st') n -> st' 0%nat = st' 1%nat.
Proof.
  intros H0 H.
  assert (E : beval st' (BEq (AVar 0%nat) (AVar 1%nat)) = true).
  { apply (invariant_rule_sound P count_inv (BEq (AVar 0%nat) (AVar 1%nat)) count_test count_inv
             count_body) with (st := st) (n := n); [| | | | exact H].
    - intros s Hs. exact Hs.
    - intros s s' k Hinv Hb Hc. unfold count_body in Hc. inversion Hc; subst.
      unfold count_inv, count_test in *. simpl in *.
      unfold update. simpl. apply Z.leb_le. apply Z.ltb_lt in Hb. lia.
    - intros s Hinv Hb. unfold count_inv, count_test in *. simpl in *.
      apply Z.leb_le in Hinv. apply Z.ltb_ge in Hb. apply Z.eqb_eq. lia.
    - unfold count_inv. simpl. apply Z.leb_le. exact H0. }
  simpl in E. apply Z.eqb_eq. exact E.
Qed.

(** The counting loop ends normally from every state, executing no check. *)
Lemma count_loop_terminates (P : program) (st : state) :
  exists st', exec P count_loop st (Done st') 0%nat.
Proof.
  assert (H : forall m s, s 1%nat - s 0%nat <= Z.of_nat m ->
                exists s', exec P count_loop s (Done s') 0%nat).
  { induction m as [| m IH]; intros s Hs.
    - exists s. apply XWhileEnd. unfold count_test. simpl. apply Z.ltb_ge. lia.
    - destruct (Z.ltb (s 0%nat) (s 1%nat)) eqn:E.
      + set (s1 := update s 0%nat (aeval s (AAdd (AVar 0%nat) (ANum 1)))).
        destruct (IH s1) as [s' Hs'].
        { unfold s1, update. simpl. lia. }
        exists s'. apply (xwhile P s s1 _ _ _ _ 0 0); auto.
        apply XAssign.
      + exists s. apply XWhileEnd. unfold count_test. simpl. exact E. }
  apply (H (Z.to_nat (st 1%nat - st 0%nat))). lia.
Qed.

(**md ## Bounded unrolling

A compiler without invariants can follow a loop for a fixed number of iterations: unroll it `k`
times and require that the loop has exited by then. `unroll k b c` is that program. Its last
statement is a proof obligation that the test is false.
*)

(** The loop with test [b] and body [c], unrolled [k] times. *)
Fixpoint unroll (k : nat) (b : bexp) (c : stmt) : stmt :=
  match k with
  | O => SProve (BNot b)
  | S k => SIf b (SSeq c (unroll k b c)) SSkip
  end.

(**md
**Unrolling grows the program linearly in its depth, and a loop with an invariant does not grow.**

The unrolled program has `k` copies of the body, and so `k` copies of every check in it. The loop
with an invariant has one copy, and the invariant adds no node and no check. The compiler's work
over the unrolled program, and its storage while it holds it, grow at the same rate, and so does
the emitted program if checks stand in for the unrolled proof.

- [k:] the depth.
- [c:] the body.
*)
Theorem unrolling_grows (k : nat) (b inv : bexp) (c : stmt) :
  size (unroll k b c) = (k * (size c + 3) + 1)%nat /\
  checks (unroll k b c) = (k * checks c)%nat /\
  size (SWhile b inv c) = S (size c) /\ checks (SWhile b inv c) = checks c.
Proof.
  induction k as [| k [IHs IHc]]; simpl.
  - auto.
  - split; [lia | split; [lia | auto]].
Qed.

(** From a state where the counting loop has more than [j] iterations to run, the loop unrolled
    [j] times goes wrong. *)
Lemma unroll_count_wrong (P : program) (j : nat) :
  forall st, Z.of_nat j < st 1%nat - st 0%nat ->
  exec P (unroll j count_test count_body) st Wrong 0%nat.
Proof.
  induction j as [| j IH]; intros st H; simpl.
  - apply XProveWrong. unfold count_test. simpl. apply negb_false_iff. apply Z.ltb_lt. lia.
  - apply XIfTrue; [unfold count_test; simpl; apply Z.ltb_lt; lia |].
    apply (xseq P st (update st 0%nat (aeval st (AAdd (AVar 0%nat) (ANum 1)))) _ _ _ 0 0);
      [apply XAssign | | reflexivity].
    apply IH. unfold update. simpl. lia.
Qed.

(**md
**The claim that unrolling a loop to a fixed depth settles it is false.**

The counting loop ends normally from every state. Yet for every depth there is a start state from
which the loop unrolled to that depth goes wrong: the obligation that the loop has exited is
false there. So no bounded check verifies the loop, however much work and storage it is given,
while `counting_loop_by_invariant` verifies it with three obligations.
*)
Theorem bounded_unrolling_falsified (P : program) :
  (forall st, exists st', exec P count_loop st (Done st') 0%nat) /\
  ~ exists k, forall st n, ~ exec P (unroll k count_test count_body) st Wrong n.
Proof.
  split; [apply count_loop_terminates |].
  intros [k Hk].
  apply (Hk (update (fun _ => 0) 1%nat (Z.of_nat k + 1)) 0%nat).
  apply unroll_count_wrong. unfold update. simpl. lia.
Qed.

(**md ## Recursion and termination

A function may call itself. A `decreases` measure is an integer expression that is not negative
where the function's `require` holds, and is smaller at every recursive call than at the call
that made it. The compiler checks two obligations: the measure is not negative, and the body
establishes the function's `ensure` assuming the contract of every call made with a smaller
measure. That is total correctness: the call returns.
*)

(** A call returns without going wrong, in a state where its callee's `ensure` holds. *)
Definition returns (P : program) (f : nat) (st : state) : Prop :=
  exists st' n, exec P (SCall f) st (Done st') n /\ beval st' (post (P f)) = true.

(**md
**A measure that decreases at every recursive call makes the contract total.**

Take a function and a measure that is not negative where its `require` holds. Suppose that, for
every value `k`, if every call from a state with the `require` true and the measure below `k`
returns, then from every state with the `require` true and the measure equal to `k` the body has
a run that ends normally with the `ensure` true. Then every call from a state with the `require`
true returns. The compiler's work is the two obligations, checked once on the body. Nothing is
emitted: the measure is never evaluated by a run.

- [f:] the function.
- [m:] the measure it declares.
*)
Theorem measure_gives_termination (P : program) (f : nat) (m : aexp) :
  (forall st, beval st (pre (P f)) = true -> 0 <= aeval st m) ->
  (forall k : Z,
     (forall st, beval st (pre (P f)) = true -> aeval st m < k -> returns P f st) ->
     forall st, beval st (pre (P f)) = true -> aeval st m = k ->
     exists st' n, exec P (body (P f)) st (Done st') n /\ beval st' (post (P f)) = true) ->
  forall st, beval st (pre (P f)) = true -> returns P f st.
Proof.
  intros Hm Hbody.
  assert (H : forall N st, beval st (pre (P f)) = true -> aeval st m < Z.of_nat N ->
                returns P f st).
  { induction N as [| N IH]; intros st Hpre Hlt.
    - specialize (Hm st Hpre). lia.
    - assert (Hsmaller : forall st0, beval st0 (pre (P f)) = true ->
                           aeval st0 m < aeval st m -> returns P f st0).
      { intros st0 Hpre0 Hlt0. apply (IH st0 Hpre0). lia. }
      destruct (Hbody (aeval st m) Hsmaller st Hpre eq_refl) as [st' [n [Hrun Hpost]]].
      exists st', n. split; [apply XCall; assumption | exact Hpost]. }
  intros st Hpre. apply (H (S (Z.to_nat (aeval st m))) st Hpre).
  specialize (Hm st Hpre). lia.
Qed.

(** A function that counts its argument down to zero, calling itself. It requires `0 <= x0`,
    ensures `x0 = 0`, and decreases `x0`. *)
Definition countdown (f : nat) : fdecl :=
  Fdecl (SIf (BLe (AVar 0%nat) (ANum 0)) SSkip
             (SSeq (SAssign 0%nat (ASub (AVar 0%nat) (ANum 1))) (SCall f)))
        (BLe (ANum 0) (AVar 0%nat)) (BEq (AVar 0%nat) (ANum 0)) [0%nat].

(** The countdown returns from every state its `require` admits, by its measure. *)
Lemma countdown_returns (P : program) (f : nat) :
  P f = countdown f -> forall st, beval st (pre (P f)) = true -> returns P f st.
Proof.
  intros Hf. apply (measure_gives_termination P f (AVar 0%nat)).
  - intros st H. rewrite Hf in H. simpl in H. apply Z.leb_le in H. exact H.
  - intros k IH st Hpre Hk. rewrite Hf in Hpre |- *. simpl in Hpre, Hk |- *.
    apply Z.leb_le in Hpre.
    destruct (Z.leb (st 0%nat) 0) eqn:E.
    + exists st, 0%nat. split.
      * apply XIfTrue; [exact E | apply XSkip].
      * apply Z.leb_le in E. apply Z.eqb_eq. lia.
    + set (st1 := update st 0%nat (aeval st (ASub (AVar 0%nat) (ANum 1)))).
      destruct (IH st1) as [st' [n [Hcall Hpost]]].
      { rewrite Hf. unfold st1, update. simpl. apply Z.leb_le. apply Z.leb_gt in E. lia. }
      { unfold st1, update. simpl. apply Z.leb_gt in E. lia. }
      rewrite Hf in Hpost. exists st', n. split; [| exact Hpost].
      apply XIfFalse; [exact E |].
      apply (xseq P st st1 _ _ _ 0 n); [apply XAssign | exact Hcall | reflexivity].
Qed.

(**md ## Without a measure

Without a measure, the compiler can check only partial correctness: if the call returns, the
`ensure` holds. For code that is enough, since the code after a call that never returns never
runs. For a function used as a lemma it is not. A function whose body only calls itself never
returns, so it satisfies every partial contract, `ensure false` among them.
*)

(** A function whose body is a call to itself. *)
Definition spin (g : nat) (q : bexp) : fdecl := Fdecl (SCall g) BTrue q [].

Lemma no_run_of_loop_aux (P : program) (g : nat) :
  body (P g) = SCall g -> pre (P g) = BTrue ->
  forall c st o n, exec P c st o n -> c = SCall g -> False.
Proof.
  intros Hb Hp c st o n H. induction H; intros Hc; try discriminate Hc;
    injection Hc as ->.
  - rewrite Hp in H. discriminate H.
  - apply IHexec. exact Hb.
  - apply IHexec. exact Hb.
  - apply IHexec. exact Hb.
Qed.

(**md
**A function whose body only calls itself has no run.**

There is no run of the call at all: not one that returns, not one that traps and not one that
goes wrong. Every partial contract is therefore true of it, including the contract whose `ensure`
is false. Checking partial correctness of such a function costs the compiler nothing, and tells
it nothing.
*)
Theorem no_run_of_loop (P : program) (g : nat) :
  body (P g) = SCall g -> pre (P g) = BTrue ->
  forall st o n, ~ exec P (SCall g) st o n.
Proof.
  intros Hb Hp st o n H. apply (no_run_of_loop_aux P g Hb Hp _ st o n H eq_refl).
Qed.

(** A function is partially correct when every run of its body from a state where its `require`
    holds, and that ends normally, ends where its `ensure` holds. *)
Definition partially_correct (P : program) (f : nat) : Prop :=
  forall st st' n, beval st (pre (P f)) = true -> exec P (body (P f)) st (Done st') n ->
  beval st' (post (P f)) = true.

(** A function whose body only calls itself is partially correct, whatever it ensures. *)
Lemma spin_partially_correct (P : program) (g : nat) (q : bexp) :
  P g = spin g q -> partially_correct P g.
Proof.
  intros Hg st st' n _ H. exfalso.
  rewrite Hg in H. simpl in H.
  apply (no_run_of_loop P g) with (st := st) (o := Done st') (n := n);
    [rewrite Hg; reflexivity | rewrite Hg; reflexivity | exact H].
Qed.

(**md
**The claim that a partially correct contract can be used as a lemma is false.**

A compiler that took every partially correct contract as a fact usable in a proof, namely that from
its `require` the call returns in a state where its `ensure` holds, could derive false: the
function whose body only calls itself, with `ensure false`, is partially correct. So a function
used inside a contract, or called as a lemma, needs a `decreases` measure, which is what
`measure_gives_termination` turns into a returned state. A function used only as code does not.
*)
Theorem partial_contract_as_fact_falsified :
  ~ (forall (P : program) (f : nat), partially_correct P f ->
       forall st, beval st (pre (P f)) = true -> returns P f st).
Proof.
  intros H.
  set (P := fun _ : nat => spin 0 BFalse).
  assert (Hpc : partially_correct P 0) by (apply (spin_partially_correct P 0 BFalse); reflexivity).
  destruct (H P 0%nat Hpc (fun _ => 0) eq_refl) as [st' [n [_ Hpost]]].
  simpl in Hpost. discriminate Hpost.
Qed.

(**md ## Recursive predicates

A predicate used in contracts may be defined by recursion. If it is admitted without a
well-founded definition, its defining equation is taken as an axiom. A predicate defined as its
own negation then gives a proposition equivalent to its negation.
*)

(**md
**The claim that a predicate may be defined as its own negation is false.**

No proposition is equivalent to its own negation. A compiler that admitted such a definition
would hold a contradiction, from which every contract follows, `ensure false` included. So a
recursive predicate needs a well-founded definition, which asks the compiler for the same kind of
obligation as a `decreases` measure: work at the definition, and nothing emitted.
*)
Theorem self_negating_predicate_falsified : ~ exists p : Prop, p <-> ~ p.
Proof.
  intros [p [H1 H2]].
  assert (Hn : ~ p) by (intros Hp; exact (H1 Hp Hp)).
  exact (Hn (H2 Hn)).
Qed.

(** A self-negating predicate would make every contract hold in every state. *)
Lemma self_negation_proves_every_contract :
  (exists p : Prop, p <-> ~ p) -> forall (st : state) (b : bexp), beval st b = true.
Proof.
  intros H. exfalso. exact (self_negating_predicate_falsified H).
Qed.
