From Stdlib Require Import ZArith List Bool Lia.
From Stdlib Require Import Sorting.Permutation.
Import ListNotations.
From Clef Require Import RFC0004.Language.
Open Scope Z_scope.

(**md # Discharge

An obligation is a Boolean expression the compiler must show true at a program point, given the
facts it knows there. It is the requirement of a primitive operation, a `prove`, or the `require`
of a callee at a call site. The RFC proposes that the compiler try a fixed sequence of stages on
each obligation, cheapest first:

1. evaluation of a constant obligation;
2. lookup among the known facts;
3. cached theorems and range analysis;
4. an SMT solver;
5. an explicit proof the programmer writes.

This module models a stage as a function that may answer, and a cascade as stages tried in order.
It weighs the order. The ledger it bears on is compiler work: a stage that answers stops the
cascade, so an obligation the first stage decides costs only that stage. The order never changes
which obligations are decided, only what deciding them costs.

The first two stages are defined here. The others are any stage that is sound, which is all the
theorems ask of them.
*)

(**md ## Verdicts and stages *)

(** What a stage says about an obligation. *)
Inductive verdict : Type :=
| Proved
| Refuted
| Unknown.

(** A stage: given the facts and an obligation, a verdict. *)
Definition stage : Type := list bexp -> bexp -> verdict.

(** A stage is sound when [Proved] means the obligation holds in every state where the facts hold,
    and [Refuted] means it is false in every such state. [Unknown] promises nothing.
    - [s:] the stage. *)
Definition sound_stage (s : stage) : Prop :=
  forall G b,
    (s G b = Proved -> forall st, holds st G -> beval st b = true) /\
    (s G b = Refuted -> forall st, holds st G -> beval st b = false).

(** Constant evaluation: an obligation that reads no variable has one value, computed in any
    state. It ignores the facts. *)
Definition const_stage : stage := fun _ b =>
  if closed b then (if beval (fun _ => 0) b then Proved else Refuted) else Unknown.

(** Lookup among the facts: an obligation that is a fact is proved, and one whose negation is a
    fact is refuted. Facts are compared by their syntax. *)
Definition fact_stage : stage := fun G b =>
  if existsb (bexp_eqb b) G then Proved
  else if existsb (bexp_eqb (BNot b)) G then Refuted
  else Unknown.

(**md
**Constant evaluation is sound.**

An obligation with no variable is decided by evaluating it once. It is the cheapest stage, and it
needs no facts, so it costs the compiler no storage either.
*)
Theorem const_stage_sound : sound_stage const_stage.
Proof.
  intros G b. unfold const_stage. destruct (closed b) eqn:C.
  - destruct (beval (fun _ => 0) b) eqn:E; split; intros H st _; try discriminate;
      rewrite (closed_beval b st (fun _ => 0) C); exact E.
  - split; intros H; discriminate.
Qed.

(**md
**Lookup among the facts is sound.**

An obligation found among the facts holds wherever they do, and one whose negation is found is false
wherever they hold. The stage costs a search of the facts, and it is only as strong as the facts the
compiler chose to keep, which is the compiler storage this stage depends on.
*)
Theorem fact_stage_sound : sound_stage fact_stage.
Proof.
  intros G b. unfold fact_stage. split; intros H st HG.
  - destruct (existsb (bexp_eqb b) G) eqn:E1.
    + apply existsb_exists in E1 as [g [Hg Eq]]. apply bexp_eqb_true in Eq. subst g.
      apply HG. exact Hg.
    + destruct (existsb (bexp_eqb (BNot b)) G); discriminate.
  - destruct (existsb (bexp_eqb b) G) eqn:E1; [discriminate |].
    destruct (existsb (bexp_eqb (BNot b)) G) eqn:E2; [| discriminate].
    apply existsb_exists in E2 as [g [Hg Eq]]. apply bexp_eqb_true in Eq. subst g.
    specialize (HG _ Hg). simpl in HG. apply negb_true_iff in HG. exact HG.
Qed.

(**md ## The cascade *)

(** A cascade: stages tried in order, each with the cost of running it once. *)
Definition cascade : Type := list (stage * nat).

(** The verdict of the first stage that answers, and the summed cost of the stages run. No stage
    after the one that answers is run.
    - [C:] the cascade.
    - [G:] the facts.
    - [b:] the obligation. *)
Fixpoint run (C : cascade) (G : list bexp) (b : bexp) : verdict * nat :=
  match C with
  | [] => (Unknown, 0%nat)
  | (s, k) :: C' =>
      match s G b with
      | Unknown => (fst (run C' G b), (k + snd (run C' G b))%nat)
      | v => (v, k)
      end
  end.

(** The cascade read as one stage: its verdict, without its cost.
    - [C:] the cascade. *)
Definition decide (C : cascade) : stage := fun G b => fst (run C G b).

(**md
**A cascade of sound stages is sound.**

Whatever the stages and their order, a cascade proves only what holds and refutes only what is
false. Adding a stage, such as a solver behind the cheap stages, cannot make the compiler accept a
program it should reject.
*)
Theorem cascade_sound (C : cascade) :
  (forall p, In p C -> sound_stage (fst p)) -> sound_stage (decide C).
Proof.
  induction C as [| [s k] C IH]; intros HC G b.
  - unfold decide. simpl. split; discriminate.
  - pose proof (HC (s, k) (or_introl eq_refl) G b) as [H1 H2]. simpl in H1, H2.
    unfold decide. simpl. destruct (s G b) eqn:E; simpl.
    + split; [intros _; apply H1; reflexivity | discriminate].
    + split; [discriminate | intros _; apply H2; reflexivity].
    + exact (IH (fun p Hp => HC p (or_intror Hp)) G b).
Qed.

(**md
**A constant obligation never reaches a solver.**

With constant evaluation first, an obligation that reads no variable is always decided, and it
costs exactly the first stage. No later stage runs on it, however expensive the later stages are.
*)
Theorem closed_obligations_never_reach_a_solver (C : cascade) (k : nat) (G : list bexp)
    (b : bexp) :
  closed b = true ->
  fst (run ((const_stage, k) :: C) G b) <> Unknown /\ snd (run ((const_stage, k) :: C) G b) = k.
Proof.
  intros Hc. simpl. unfold const_stage. rewrite Hc.
  destruct (beval (fun _ => 0) b); simpl; split; try discriminate; reflexivity.
Qed.

(** The requirement `i < 5` of a function over an array of five, stated over its parameter, which
    is variable 0. *)
Definition below_five : bexp := BLt (AVar 0%nat) (ANum 5).

(**md
**A call with a constant argument is decided by constant evaluation.**

```fsharp
let getAt (i: int) =
    require (i < 5)
    ...
getAt 3   // obligation 3 < 5: proved
getAt 7   // obligation 7 < 5: refuted
```

The obligation at a call site is the requirement with the argument substituted. When the argument
is a constant the obligation is closed, and the first stage decides it at the cost of one
evaluation. The call `getAt 7` is refuted at compile time rather than left to a run-time check.
*)
Theorem constant_call_sites_are_decided (C : cascade) (k : nat) (G : list bexp) :
  run ((const_stage, k) :: C) G (bsubst 0%nat (ANum 3) below_five) = (Proved, k) /\
  run ((const_stage, k) :: C) G (bsubst 0%nat (ANum 7) below_five) = (Refuted, k).
Proof.
  split; reflexivity.
Qed.

(**md
**A refuted requirement is a real error, not a false alarm.**

If a sound stage refutes the requirement of a primitive operation under the facts known at it, then
every state those facts describe runs the operation outside its requirement. Where the facts hold
in some state that reaches the operation, the program goes `Wrong` there. The compiler may
therefore report a refutation as an error.

- [s:] a sound stage, for example a cascade read by `decide`.
- [G:] the facts at the operation.
- [st:] a state that satisfies the facts.
*)
Theorem refuted_requirement_goes_wrong (P : program) (s : stage) (G : list bexp) (st : state)
    (x : var) (r : bexp) (a : aexp) :
  sound_stage s -> s G r = Refuted -> holds st G -> exec P (SPrim x r a) st Wrong 0.
Proof.
  intros Hs Hr HG. apply XPrimWrong. exact (proj2 (Hs G r) Hr st HG).
Qed.

(**md ## The order of the stages *)

(** A cascade leaves an obligation unknown exactly when every one of its stages does. *)
Lemma run_unknown_iff (C : cascade) (G : list bexp) (b : bexp) :
  fst (run C G b) = Unknown <-> forall p, In p C -> fst p G b = Unknown.
Proof.
  induction C as [| [s k] C IH]; simpl.
  - split; [intros _ p [] | reflexivity].
  - destruct (s G b) eqn:E; simpl.
    + split; [discriminate |]. intros H. specialize (H (s, k) (or_introl eq_refl)).
      simpl in H. congruence.
    + split; [discriminate |]. intros H. specialize (H (s, k) (or_introl eq_refl)).
      simpl in H. congruence.
    + rewrite IH. split.
      * intros H p [<- | Hp]; [exact E | apply H; exact Hp].
      * intros H p Hp. apply H. right. exact Hp.
Qed.

(** Two sound stages that both answer give the same answer, when some state satisfies the facts. *)
Lemma sound_stages_agree (s1 s2 : stage) (G : list bexp) (b : bexp) (st : state) :
  sound_stage s1 -> sound_stage s2 -> holds st G ->
  s1 G b <> Unknown -> s2 G b <> Unknown -> s1 G b = s2 G b.
Proof.
  intros H1 H2 HG U1 U2.
  destruct (H1 G b) as [P1 R1]. destruct (H2 G b) as [P2 R2].
  destruct (s1 G b) eqn:E1, (s2 G b) eqn:E2; try reflexivity; try contradiction.
  - pose proof (P1 eq_refl st HG). pose proof (R2 eq_refl st HG). congruence.
  - pose proof (R1 eq_refl st HG). pose proof (P2 eq_refl st HG). congruence.
Qed.

(**md
**The order of the stages changes the cost of a cascade, not its strength.**

Any reordering of the stages leaves the same obligations undecided. Where the stages are sound and
the facts are consistent, it also gives the same verdict on every obligation it decides. Ordering
the stages cheapest first is therefore a choice about compiler work alone, and it can be made, or
changed between compiler versions, without changing which programs are accepted.
`stage_order_changes_cost` shows that the cost does change.

- [C:] the cascade.
- [C':] the same stages in another order.
*)
Theorem stage_order_changes_cost_not_strength (C C' : cascade) (G : list bexp) (b : bexp) :
  Permutation C C' ->
  (fst (run C G b) = Unknown <-> fst (run C' G b) = Unknown) /\
  ((forall p, In p C -> sound_stage (fst p)) -> (exists st, holds st G) ->
   fst (run C G b) <> Unknown -> fst (run C G b) = fst (run C' G b)).
Proof.
  intros HP.
  assert (Same : fst (run C G b) = Unknown <-> fst (run C' G b) = Unknown).
  { rewrite !run_unknown_iff. split; intros H p Hp; apply H.
    - apply (Permutation_in p (Permutation_sym HP)). exact Hp.
    - apply (Permutation_in p HP). exact Hp. }
  split; [exact Same |]. intros HS [st HG] U.
  assert (HS' : forall p, In p C' -> sound_stage (fst p)).
  { intros p Hp. apply HS. apply (Permutation_in p (Permutation_sym HP)). exact Hp. }
  apply (sound_stages_agree (decide C) (decide C') G b st (cascade_sound C HS)
           (cascade_sound C' HS') HG U).
  unfold decide. intros E. apply U. apply Same. exact E.
Qed.

(** Constant evaluation before lookup decides `true` at the cost of the first; lookup first pays
    for both. *)
Lemma stage_order_changes_cost :
  exists C C' G b, Permutation C C' /\ fst (run C G b) = fst (run C' G b) /\
                   snd (run C G b) <> snd (run C' G b).
Proof.
  exists [(const_stage, 1%nat); (fact_stage, 5%nat)], [(fact_stage, 5%nat); (const_stage, 1%nat)],
         [], BTrue.
  split; [apply perm_swap |]. split; reflexivity || (simpl; discriminate).
Qed.

(**md ## When a cheap stage pays for itself

A cheap stage in front of an expensive one runs on every obligation, and saves the expensive stage
on each obligation it decides. The workload is the list of obligations a compilation meets, each
with its facts.
*)

(** Whether a stage decides an obligation of the workload. *)
Definition resolves (s : stage) (o : list bexp * bexp) : bool :=
  match s (fst o) (snd o) with Unknown => false | _ => true end.

(** The compiler work of running a cascade on every obligation of a workload. *)
Fixpoint total_cost (C : cascade) (W : list (list bexp * bexp)) : nat :=
  match W with
  | [] => 0%nat
  | o :: W' => (snd (run C (fst o) (snd o)) + total_cost C W')%nat
  end.

(** The number of obligations of a workload a stage decides, and the number it does not. *)
Definition decided (s : stage) (W : list (list bexp * bexp)) : nat :=
  length (filter (resolves s) W).

Definition undecided (s : stage) (W : list (list bexp * bexp)) : nat :=
  length (filter (fun o => negb (resolves s o)) W).

Lemma decided_undecided (s : stage) (W : list (list bexp * bexp)) :
  length W = (decided s W + undecided s W)%nat.
Proof.
  unfold decided, undecided. induction W as [| o W IH]; simpl; [reflexivity |].
  destruct (resolves s o); simpl; lia.
Qed.

(** One stage alone costs its cost on every obligation. *)
Lemma total_cost_one (B : stage) (cb : nat) (W : list (list bexp * bexp)) :
  total_cost [(B, cb)] W = (cb * length W)%nat.
Proof.
  induction W as [| o W IH]; simpl; [lia |].
  rewrite IH. destruct (B (fst o) (snd o)); simpl; lia.
Qed.

(** Two stages cost the first on every obligation, and the second on those the first leaves. *)
Lemma total_cost_two (A B : stage) (ca cb : nat) (W : list (list bexp * bexp)) :
  total_cost [(A, ca); (B, cb)] W = (ca * length W + cb * undecided A W)%nat.
Proof.
  unfold undecided, resolves. induction W as [| o W IH]; simpl; [lia |].
  rewrite IH. destruct (A (fst o) (snd o)); simpl;
    try (destruct (B (fst o) (snd o)); simpl); lia.
Qed.

(**md
**A cheap stage in front of an expensive one pays exactly when what it saves covers its cost.**

Let a stage `A` cost `ca`, and a stage `B` cost `cb` and decide every obligation `A` decides. On a
workload `W`, running `A` then `B` decides the same obligations as `B` alone. It costs
`ca * |W| + cb * u`, where `u` is the number of obligations `A` leaves, while `B` alone costs
`cb * |W|`. The first is no more than the second exactly when `ca * |W|` is at most `cb` times the
number of obligations `A` decides.

This is the compiler-work argument for constant evaluation and fact lookup in front of a solver:
they cost little on every obligation, and each obligation they decide saves a solver call. It also
says when the argument fails: a stage that rarely decides anything is a cost on every obligation.

- [A:] the cheap stage.
- [B:] the expensive stage.
- [ca:] the cost of running the cheap stage once.
- [cb:] the cost of running the expensive stage once.
- [W:] the workload.
*)
Theorem cheap_stage_first_pays (A B : stage) (ca cb : nat) (W : list (list bexp * bexp)) :
  (forall o, In o W -> resolves A o = true -> resolves B o = true) ->
  (forall o, In o W ->
     fst (run [(A, ca); (B, cb)] (fst o) (snd o)) = Unknown <->
     fst (run [(B, cb)] (fst o) (snd o)) = Unknown) /\
  total_cost [(A, ca); (B, cb)] W = (ca * length W + cb * undecided A W)%nat /\
  total_cost [(B, cb)] W = (cb * length W)%nat /\
  ((total_cost [(A, ca); (B, cb)] W <= total_cost [(B, cb)] W)%nat <->
   (ca * length W <= cb * decided A W)%nat).
Proof.
  intros Hsub. split; [| split; [| split]].
  - intros o Ho. specialize (Hsub o Ho). unfold resolves in Hsub. simpl.
    destruct (A (fst o) (snd o)) eqn:EA; simpl;
      destruct (B (fst o) (snd o)) eqn:EB; simpl; split; intros H;
      try discriminate; try reflexivity;
      specialize (Hsub eq_refl); discriminate.
  - apply total_cost_two.
  - apply total_cost_one.
  - rewrite total_cost_two, total_cost_one, (decided_undecided A W).
    rewrite !Nat.mul_add_distr_l. lia.
Qed.

(**md ## What an unknown verdict means *)

(**md
**The claim that `Unknown` means the obligation fails is false.**

`Unknown` is the absence of an answer, not a negative one. With constant evaluation and fact lookup,
the fact `i < 5` and the obligation `i < 6` give `Unknown`, although the obligation follows from the
fact. A compiler that reported every undecided obligation as an error would reject correct
programs. An undecided obligation goes on to a stronger stage, to an explicit proof, or, where the
RFC allows it, to a run-time check.
*)
Theorem unknown_is_not_refuted_falsified :
  ~ (forall (C : cascade) (G : list bexp) (b : bexp),
       (forall p, In p C -> sound_stage (fst p)) ->
       fst (run C G b) = Unknown ->
       forall st, holds st G -> beval st b = false).
Proof.
  intros H.
  assert (HS : forall p, In p [(const_stage, 1%nat); (fact_stage, 1%nat)] -> sound_stage (fst p)).
  { intros p [<- | [<- | []]]; [exact const_stage_sound | exact fact_stage_sound]. }
  assert (HU : fst (run [(const_stage, 1%nat); (fact_stage, 1%nat)] [below_five]
                     (BLt (AVar 0%nat) (ANum 6))) = Unknown) by reflexivity.
  assert (HG : holds (fun _ => 0) [below_five]).
  { apply holds_cons. split; [reflexivity | apply holds_nil]. }
  pose proof (H _ _ _ HS HU (fun _ => 0) HG) as E. discriminate E.
Qed.
