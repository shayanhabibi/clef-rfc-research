From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From Clef Require Import RFC0004.Language RFC0004.Elaboration RFC0004.Width.
Open Scope Z_scope.

(**md # Incremental compilation and provenance

A compiler that recompiles only what an edit changes must know what each result depends on. A
compiler that keeps evidence between compilations must know when that evidence is still good. The
specification asks for both. Reused evidence must have its premises established again or kept as
hypotheses, and is invalidated when a premise changes
([Conformance §6.1](https://clef-lang.com/spec/draft/conformance/#61-verification-evidence-and-composition),
items 1, 2 and 6). Every judgment records its dependencies, and reuse revalidates them
([Program Hypergraph §5.1](https://clef-lang.com/spec/draft/program-hypergraph/#51-scoped-re-evaluation-and-witness-authorization)).
Every range fact keeps its derivation provenance
([Width Inference §2.1](https://clef-lang.com/spec/draft/width-inference/#21-relational-guards-and-immutable-values)).
This module shows that declared contracts in exact arithmetic make each of these cheap.

- **A contract is the unit of invalidation.** Elaborating a function reads its own declaration
  and the contracts of the functions it calls, and nothing else: not their bodies and not its
  callers (`elaboration_reads_only_contracts`). So an edit to a body re-elaborates that function
  alone (`body_edit_reelaborates_one_function`, `recompiling_one_body_suffices`). An edit to a
  contract re-elaborates the function and its direct callers, and no caller of theirs
  (`contract_edit_reaches_only_direct_callers`, `recompiling_the_affected_functions_suffices`).
  The safety and refinement theorems of [Elaboration](Clef.RFC0004.Elaboration.html) then hold of
  the patched program, because it is verified exactly as a program compiled from scratch is.
- **A `require` cuts the dependency of widths on callers.** Width inference sizes a shared formal
  from the join of the arguments its call sites supply (§2.3). One new caller then changes the
  width of the shared body. A `require` gives the formal its range from the declaration alone, so
  the body's widths stay fixed and a caller out of range is refused at its own call site
  (`joined_width_moves_with_its_callers`).
- **Provenance is local and linear.** Every fact the elaborator holds comes from a node of the
  body or from the `ensure` of a function the body calls (`facts_have_origins`). Those origins
  read no other part of the program (`origins_read_only_contracts`), and a node has at most three
  (`provenance_is_linear`). So the derivation provenance §2.1 asks for is a pointer into the body
  or into a callee's contract.
- **Stored verdicts never go stale.** A verdict is an obligation with the premises it was settled
  under. Its validity mentions no program, no compilation and no width. So a store filled by any
  earlier compilation is sound in every later one, provided an entry is used only where its
  premises are facts (`reused_verdicts_are_sound`, `reused_evidence_never_goes_wrong`). A change
  upstream turns a hit into a miss, never into a false hit, and reuse never adds a check
  (`reuse_never_adds_a_check`).
- **That needs exact arithmetic.** Read at a width, a verdict valid in 16 bits is false in 8
  (`wrapped_verdict_goes_stale`), so a change of width, which one new caller can cause, would
  invalidate it. Read exactly, a verdict holds in every representation that covers it
  (`exact_verdict_survives_resizing`). Re-sizing then costs the capacity check of
  [Width](Clef.RFC0004.Width.html), which is syntactic, and no new proof.

| Edit | Re-elaborated, with declared contracts | Without them |
|---|---|---|
| A body, its contract unchanged | That function | Every caller that reanalyses the body ([Inference](Clef.RFC0004.Inference.html)) |
| A contract | The function and its direct callers | The same, and every caller whose inferred requirement it changes, transitively |
| An argument at a call site | That call site's obligation | The callee's widths, under the join of call sites, and every fact derived from them |
| A width | The capacity of each check that reads the value, with no solver | Every verdict that mentions the value, if contracts are read at a width |

The middle column is proved here. In the right-hand column, the join row and the width row are
proved by `joined_width_moves_with_its_callers` and `wrapped_verdict_goes_stale`. The first two rows
are argued from [Inference](Clef.RFC0004.Inference.html), whose model has no calls, and are not
proved.

The research note records that the implementation's verdict cache reuses only obligations with no
numeric comparison. In this model a numeric obligation is reusable on the same terms as any other,
because its arithmetic is exact and its premises travel with it.

The theorems hold for any prover and either policy. The examples at the end are a two-function
program, verified once and then edited, with the edit recompiled by the theorems above.
*)

(**md ## What a function reads *)

(** The functions a statement calls. *)
Fixpoint calls (c : stmt) : list nat :=
  match c with
  | SCall f => [f]
  | SSeq c1 c2 | SIf _ c1 c2 => calls c1 ++ calls c2
  | SWhile _ _ c => calls c
  | SSkip | SAssign _ _ | SPrim _ _ _ | SProve _ | SAssert _ => []
  end.

(** What a function shows its callers: its `require`, its `ensure` and its `modifies`. *)
Definition contract (d : fdecl) : bexp * bexp * list var := (pre d, post d, modifies d).

(** Two programs give every function [c] calls the same contract. *)
Definition same_contracts (P P' : program) (c : stmt) : Prop :=
  forall g, In g (calls c) -> contract (P' g) = contract (P g).

Lemma same_contracts_app_l (P P' : program) (c1 c2 : stmt) :
  (forall g, In g (calls c1 ++ calls c2) -> contract (P' g) = contract (P g)) ->
  same_contracts P P' c1.
Proof. intros H g Hg. apply H. apply in_or_app. left. exact Hg. Qed.

Lemma same_contracts_app_r (P P' : program) (c1 c2 : stmt) :
  (forall g, In g (calls c1 ++ calls c2) -> contract (P' g) = contract (P g)) ->
  same_contracts P P' c2.
Proof. intros H g Hg. apply H. apply in_or_app. right. exact Hg. Qed.

Lemma assigned_same (P P' : program) (c : stmt) :
  same_contracts P P' c -> assigned P' c = assigned P c.
Proof.
  induction c as [| x a | x r a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | b inv c0 IH | b | b | f];
    intros H; cbn [assigned]; try reflexivity.
  - rewrite (IH1 (same_contracts_app_l P P' c1 c2 H)), (IH2 (same_contracts_app_r P P' c1 c2 H)).
    reflexivity.
  - rewrite (IH1 (same_contracts_app_l P P' c1 c2 H)), (IH2 (same_contracts_app_r P P' c1 c2 H)).
    reflexivity.
  - apply IH. exact H.
  - specialize (H f (or_introl eq_refl)). unfold contract in H. injection H as _ _ Hm. exact Hm.
Qed.

Lemma elab_same (pv : prover) (pol : policy) (P P' : program) (c : stmt) :
  same_contracts P P' c -> forall G, elab pv pol P' G c = elab pv pol P G c.
Proof.
  induction c as [| x a | x r a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | b inv c0 IH | b | b | f];
    intros H G; cbn [elab]; try reflexivity.
  - rewrite (IH1 (same_contracts_app_l P P' c1 c2 H)).
    destruct (elab pv pol P G c1) as [[c1' G1] |]; [| reflexivity].
    rewrite (IH2 (same_contracts_app_r P P' c1 c2 H)). reflexivity.
  - rewrite (IH1 (same_contracts_app_l P P' c1 c2 H)), (IH2 (same_contracts_app_r P P' c1 c2 H)).
    reflexivity.
  - unfold loop_frame. rewrite (assigned_same P P' c0 H), (IH H). reflexivity.
  - specialize (H f (or_introl eq_refl)). unfold contract in H. injection H as Hpre Hpost Hmod.
    rewrite Hpre, Hpost, Hmod. reflexivity.
Qed.

(**md
**Elaborating a function reads its own declaration and the contracts of its callees, and nothing
else.**

Two programs that agree on a function's declaration and on the contract of every function its body
calls elaborate it to the same result. The bodies of its callees, its own callers and every other
function are not read. So the result can be stored under a key made of these declarations alone.

- [P:] the program the function was compiled in.
- [P':] the program it is compiled in now.
- [f:] the function.
*)
Theorem elaboration_reads_only_contracts (pv : prover) (pol : policy) (P P' : program) (f : nat) :
  P' f = P f -> same_contracts P P' (body (P f)) -> elab_fun pv pol P' f = elab_fun pv pol P f.
Proof.
  intros Ef H. unfold elab_fun. rewrite Ef, (elab_same pv pol P P' _ H), (assigned_same P P' _ H).
  reflexivity.
Qed.

(**md ## What an edit invalidates *)

(** Two programs that differ at most in the function [g]. *)
Definition differ_only_at (g : nat) (P P' : program) : Prop := forall h, h <> g -> P' h = P h.

(** The functions an edit to [g] can change: [g] itself and the functions whose bodies call it. *)
Definition affected (P : program) (g f : nat) : Prop := f = g \/ In g (calls (body (P f))).

(**md
**An edit to a body that keeps its contract changes the elaboration of no other function.**

- [g:] the function whose body was edited.
*)
Theorem body_edit_reelaborates_one_function (pv : prover) (pol : policy) (P P' : program)
  (g : nat) :
  differ_only_at g P P' -> contract (P' g) = contract (P g) ->
  forall f, f <> g -> elab_fun pv pol P' f = elab_fun pv pol P f.
Proof.
  intros Hd Hc f Hf. apply elaboration_reads_only_contracts; [apply Hd; exact Hf |].
  intros h _. destruct (Nat.eq_dec h g) as [-> | Hh]; [exact Hc | rewrite (Hd h Hh); reflexivity].
Qed.

(**md
**An edit to a contract changes the elaboration of its direct callers at most.**

A function that does not call `g` elaborates as before, whatever `g`'s contract and body now are.
That includes a function that calls a caller of `g`: the contract of that caller is unchanged, and
it is all the function reads.

- [g:] the function whose contract, body or both were edited.
*)
Theorem contract_edit_reaches_only_direct_callers (pv : prover) (pol : policy) (P P' : program)
  (g : nat) :
  differ_only_at g P P' ->
  forall f, f <> g -> ~ In g (calls (body (P f))) -> elab_fun pv pol P' f = elab_fun pv pol P f.
Proof.
  intros Hd f Hf Hn. apply elaboration_reads_only_contracts; [apply Hd; exact Hf |].
  intros h Hh. assert (Hne : h <> g) by (intros ->; contradiction). rewrite (Hd h Hne).
  reflexivity.
Qed.

(**md
**Recompiling the affected functions, and keeping every other result, verifies the edited
program.**

After an edit to `g`, elaborate `g` and its direct callers again and keep the stored body of every
other function. The result is verified, so `elaborated_program_never_goes_wrong` and
`elaboration_only_turns_wrong_into_trap` hold of it exactly as of a program compiled from scratch.

- [B:] the stored bodies, which verify the program before the edit.
- [B':] the bodies after recompiling the affected functions.
- [g:] the edited function.
*)
Theorem recompiling_the_affected_functions_suffices (pv : prover) (pol : policy)
  (P P' : program) (B B' : nat -> stmt) (g : nat) :
  verified pv pol P B -> differ_only_at g P P' ->
  (forall f, affected P g f -> elab_fun pv pol P' f = Some (B' f)) ->
  (forall f, ~ affected P g f -> B' f = B f) ->
  verified pv pol P' B'.
Proof.
  intros Hv Hd Ha Hn f.
  destruct (Nat.eq_dec f g) as [-> | Hf]; [apply Ha; left; reflexivity |].
  destruct (in_dec Nat.eq_dec g (calls (body (P f)))) as [Hc | Hc];
    [apply Ha; right; exact Hc |].
  rewrite (contract_edit_reaches_only_direct_callers pv pol P P' g Hd f Hf Hc).
  rewrite (Hn f (fun H => match H with or_introl E => Hf E | or_intror Hi => Hc Hi end)).
  apply Hv.
Qed.

(**md
**After an edit to one body that keeps its contract, recompiling that body alone verifies the
program.**

- [b:] the new elaborated body of [g].
*)
Theorem recompiling_one_body_suffices (pv : prover) (pol : policy) (P P' : program)
  (B : nat -> stmt) (g : nat) (b : stmt) :
  verified pv pol P B -> differ_only_at g P P' -> contract (P' g) = contract (P g) ->
  elab_fun pv pol P' g = Some b ->
  verified pv pol P' (fun f => if Nat.eqb f g then b else B f).
Proof.
  intros Hv Hd Hc Hb f. destruct (Nat.eqb f g) eqn:E.
  - apply Nat.eqb_eq in E. subst. exact Hb.
  - apply Nat.eqb_neq in E.
    rewrite (body_edit_reelaborates_one_function pv pol P P' g Hd Hc f E). apply Hv.
Qed.

(**md ## Widths from callers, or from a contract

Width inference gives a formal parameter shared by several call sites the join of the arguments
they supply (§2.3), and sizes the shared body from it. The width of the body then depends on every
caller. The `double` function of [Width](Clef.RFC0004.Width.html) takes its range from its
`require` instead.
*)

(** The range of a formal shared by its call sites: the hull of the arguments they supply. *)
Fixpoint site_hull (ks : list Z) : option range :=
  match ks with
  | [] => None
  | k :: ks' =>
      match site_hull ks' with
      | None => Some (k, k)
      | Some r => Some (hull (k, k) r)
      end
  end.

(** The representation of `x + x` when `x` has the join of the arguments [ks]. *)
Definition joined_width (ks : list Z) : option rep :=
  option_map rep_of (arange (fun _ => site_hull ks) twice).

(** The representation of `x + x` when `x` has the range its `require` gives. *)
Definition required_width : option rep :=
  option_map rep_of (arange (ranges_of [double_pre]) twice).

(**md
**Under the join of call sites, one new caller changes the width of the shared body. Under a
`require`, it does not, and a caller out of range is refused where it calls.**

Callers supplying `3` and `50` give `x + x` seven bits. A third caller supplying `1000` gives it
eleven, so the body is re-sized, every fact derived from its widths is recomputed, and the
provenance of each of them now includes the new call site. Under `require (0 <= x && x <= 100)` the
body has eight bits whatever its callers supply, its elaboration is the one stored, and the caller
supplying `1000` is refused at its own call site.
*)
Theorem joined_width_moves_with_its_callers :
  joined_width [3; 50] = Some (Rep false 7) /\
  joined_width [3; 50; 1000] = Some (Rep false 11) /\
  required_width = Some byte /\
  elab_fun bound_prover Reject doubling 0 = Some double_body /\
  elab bound_prover Reject doubling [] (call_double 1000) = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(**md ## Provenance

The origins of a statement are the facts it can contribute: its guards and their negations, its
requirements, `prove`s and checks, its invariants, the equations of its assignments, and the
`ensure` of each function it calls. Every fact the elaborator holds after a statement is a fact it
held before or one of these.
*)

Fixpoint origins (P : program) (c : stmt) : list bexp :=
  match c with
  | SSkip => []
  | SAssign x a => eq_fact x a
  | SPrim x r a => r :: eq_fact x a
  | SSeq c1 c2 => origins P c1 ++ origins P c2
  | SIf b c1 c2 => b :: BNot b :: origins P c1 ++ origins P c2
  | SWhile b inv c => b :: BNot b :: inv :: origins P c
  | SProve b | SAssert b => [b]
  | SCall f => [post (P f)]
  end.

Lemma kill_incl (x : var) (G : list bexp) : incl (kill x G) G.
Proof. intros g Hg. unfold kill in Hg. apply filter_In in Hg. tauto. Qed.

(**md
**Every fact the elaborator holds after a statement was held before it or comes from one of the
statement's origins.**

- [c:] the statement.
- [G:] the facts before it.
*)
Theorem facts_have_origins (pv : prover) (pol : policy) (P : program) :
  forall c G c' G', elab pv pol P G c = Some (c', G') -> incl G' (G ++ origins P c).
Proof.
  induction c as [| x a | x r a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | b inv c0 IH | b | b | f];
    intros G c' G' He; cbn [elab] in He; cbn [origins]; intros g Hg.
  - injection He as <- <-. apply in_or_app. left. exact Hg.
  - injection He as <- <-. apply in_app_or in Hg as [Hg | Hg]; apply in_or_app;
      [right; exact Hg | left; apply (kill_incl x G g Hg)].
  - destruct (guard pv pol G r (SPrim x r a)); [| discriminate He]. injection He as <- <-.
    apply in_or_app. apply in_app_or in Hg as [Hg | Hg]; [right; right; exact Hg |].
    apply kill_incl in Hg. destruct Hg as [<- | Hg]; [right; left; reflexivity | left; exact Hg].
  - destruct (elab pv pol P G c1) as [[c1' G1] |] eqn:E1; [| discriminate He].
    destruct (elab pv pol P G1 c2) as [[c2' G2] |] eqn:E2; [| discriminate He].
    injection He as <- <-.
    apply (IH2 G1 c2' G2 E2) in Hg. apply in_app_or in Hg as [Hg | Hg].
    + apply (IH1 G c1' G1 E1) in Hg. apply in_app_or in Hg as [Hg | Hg]; apply in_or_app;
        [left; exact Hg | right; apply in_or_app; left; exact Hg].
    + apply in_or_app. right. apply in_or_app. right. exact Hg.
  - destruct (elab pv pol P (b :: G) c1) as [[c1' G1] |] eqn:E1; [| discriminate He].
    destruct (elab pv pol P (BNot b :: G) c2) as [[c2' G2] |] eqn:E2; [| discriminate He].
    injection He as <- <-.
    apply join_left in Hg. apply (IH1 (b :: G) c1' G1 E1) in Hg.
    destruct Hg as [<- | Hg]; [apply in_or_app; right; left; reflexivity |].
    apply in_app_or in Hg as [Hg | Hg]; apply in_or_app; [left; exact Hg |].
    right. right. right. apply in_or_app. left. exact Hg.
  - destruct (proves pv G inv); [| discriminate He].
    destruct (elab pv pol P (b :: inv :: loop_frame P inv c0 G) c0) as [[c0' G1] |];
      [| discriminate He].
    destruct (proves pv G1 inv); [| discriminate He]. injection He as <- <-.
    destruct Hg as [<- | [<- | Hg]].
    + apply in_or_app. right. right. left. reflexivity.
    + apply in_or_app. right. right. right. left. reflexivity.
    + apply in_or_app. left. apply (loop_frame_incl P inv c0 G g Hg).
  - destruct (proves pv G b); [| discriminate He]. injection He as <- <-.
    destruct Hg as [<- | Hg]; apply in_or_app; [right; left; reflexivity | left; exact Hg].
  - destruct (proves pv G b); injection He as <- <-;
      destruct Hg as [<- | Hg]; apply in_or_app; [right; left; reflexivity | left; exact Hg
                                                 | right; left; reflexivity | left; exact Hg].
  - destruct (guard pv pol G (pre (P f)) (SCall f)); [| discriminate He]. injection He as <- <-.
    destruct Hg as [<- | Hg]; apply in_or_app; [right; left; reflexivity |].
    left. apply (kill_all_incl _ G g Hg).
Qed.

(**md
**The origins of a body read no part of the program but the `ensure` of each function it calls.**
*)
Theorem origins_read_only_contracts (P P' : program) (c : stmt) :
  same_contracts P P' c -> origins P' c = origins P c.
Proof.
  induction c as [| x a | x r a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | b inv c0 IH | b | b | f];
    intros H; cbn [origins]; try reflexivity.
  - rewrite (IH1 (same_contracts_app_l P P' c1 c2 H)), (IH2 (same_contracts_app_r P P' c1 c2 H)).
    reflexivity.
  - rewrite (IH1 (same_contracts_app_l P P' c1 c2 H)), (IH2 (same_contracts_app_r P P' c1 c2 H)).
    reflexivity.
  - rewrite (IH H). reflexivity.
  - specialize (H f (or_introl eq_refl)). unfold contract in H. injection H as _ Hpost _.
    rewrite Hpost. reflexivity.
Qed.

Lemma eq_fact_length (x : var) (a : aexp) : (length (eq_fact x a) <= 1)%nat.
Proof. unfold eq_fact. destruct (amentions x a); simpl; lia. Qed.

(**md
**A statement has at most three origins per node.**

So the provenance of every fact in a body is one of a number of origins linear in the body's size,
and recording it costs storage linear in the body.
*)
Theorem provenance_is_linear (P : program) (c : stmt) :
  (length (origins P c) <= 3 * size c)%nat.
Proof.
  induction c as [| x a | x r a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | b inv c0 IH | b | b | f];
    cbn [origins size length]; rewrite ?length_app; try lia.
  - pose proof (eq_fact_length x a). lia.
  - pose proof (eq_fact_length x a). lia.
Qed.

(**md
**The facts at the end of a body come from its `require` and its origins.**

So every fact a body's obligations were settled from traces to its own declaration or to the
contract of a function it calls.
*)
Theorem body_facts_have_origins (pv : prover) (pol : policy) (P : program) (f : nat)
  (c' : stmt) (G' : list bexp) :
  elab pv pol P [pre (P f)] (body (P f)) = Some (c', G') ->
  incl G' (pre (P f) :: origins P (body (P f))).
Proof. intros He. apply (facts_have_origins pv pol P _ _ _ _ He). Qed.

(**md ## Stored verdicts

A verdict is an obligation together with the premises it was settled under. It is valid when the
obligation holds in every state the premises describe. Validity is a property of the verdict alone,
so it needs no program, compilation or width to state. A store of verdicts is a prover: it accepts
an obligation it holds a verdict for, when every premise of that verdict is a fact now.
*)

Definition verdict : Type := (list bexp * bexp)%type.

(** The obligation of a verdict holds wherever its premises do. *)
Definition valid (v : verdict) : Prop := forall st, holds st (fst v) -> beval st (snd v) = true.

(**md
**What a sound prover accepts is a valid verdict.**
*)
Lemma accepted_verdict_is_valid (pv : prover) (G : list bexp) (b : bexp) :
  sound pv -> pv G b = true -> valid (G, b).
Proof. intros Hs H st HG. apply (Hs G b st H HG). Qed.

(** A store of verdicts as a prover. *)
Definition reuse (C : list verdict) : prover :=
  fun G b => existsb (fun v => bexp_eqb (snd v) b && forallb (known G) (fst v)) C.

(**md
**A store of valid verdicts is a sound prover, in every program and every compilation.**

The hypothesis names no program, so a store filled while compiling one revision serves every later
one. An entry whose premises are no longer facts is not used: an upstream change makes it miss, and
never makes it accept something false. This is the revalidation of premises that §6.1 and §5.1
ask for, done by the lookup.

- [C:] the stored verdicts, each valid.
*)
Theorem reused_verdicts_are_sound (C : list verdict) : Forall valid C -> sound (reuse C).
Proof.
  intros HC G b st H HG. unfold reuse in H. apply existsb_exists in H as [v [Hv Hm]].
  apply andb_true_iff in Hm as [Eb Hp]. apply bexp_eqb_true in Eb. subst b.
  rewrite Forall_forall in HC. apply (HC v Hv st).
  intros g Hg. apply HG. apply known_in. rewrite forallb_forall in Hp. apply Hp. exact Hg.
Qed.

(** The prover of an incremental compilation: the store first, then [pv]. *)
Definition incremental (C : list verdict) (pv : prover) : prover :=
  fun G b => reuse C G b || pv G b.

Lemma incremental_sound (C : list verdict) (pv : prover) :
  Forall valid C -> sound pv -> sound (incremental C pv).
Proof.
  intros HC Hs G b st H HG. unfold incremental in H. apply orb_true_iff in H as [H | H].
  - apply (reused_verdicts_are_sound C HC G b st H HG).
  - apply (Hs G b st H HG).
Qed.

Lemma incremental_stronger (C : list verdict) (pv : prover) : stronger (incremental C pv) pv.
Proof. intros G b H. unfold incremental. rewrite H. apply orb_true_r. Qed.

(**md
**A program compiled with reused verdicts never goes wrong.**

This is `elaborated_program_never_goes_wrong` for the incremental prover. Nothing about the stored
verdicts is checked again except that their premises are facts at the point of use.
*)
Theorem reused_evidence_never_goes_wrong (C : list verdict) (pv : prover) (pol : policy)
  (P : program) (B : nat -> stmt) :
  Forall valid C -> sound pv -> verified (incremental C pv) pol P B ->
  forall c c' G G', elab (incremental C pv) pol P G c = Some (c', G') ->
  forall st o n, holds st G -> exec (target P B) c' st o n -> o <> Wrong.
Proof.
  intros HC Hs Hv c c' G G' He st o n HG H.
  apply (elaborated_program_never_goes_wrong (incremental C pv) pol P B
           (incremental_sound C pv HC Hs) Hv c c' G G' He st o n HG H).
Qed.

(**md
**Reusing verdicts never adds a check.**

Whatever the prover settles alone, the store and the prover together settle with the same facts,
and the emitted statement has no more checks.
*)
Theorem reuse_never_adds_a_check (C : list verdict) (pv : prover) (pol : policy) (P : program) :
  forall c G c1 G', elab pv pol P G c = Some (c1, G') ->
  exists c2, elab (incremental C pv) pol P G c = Some (c2, G') /\ (checks c2 <= checks c1)%nat.
Proof. apply stronger_prover_emits_fewer_checks. apply incremental_stronger. Qed.

(**md ## Verdicts and widths

A verdict read in a representation, with every value wrapping as `beval_at` of
[Width](Clef.RFC0004.Width.html) computes it, is valid at that representation only. The verdict
that `0 <= x && x <= 200` gives `100 <= x + 100` holds in sixteen bits and fails in eight, where
`200 + 100` wraps to `44`. So if contracts were read at a width, a store of verdicts would be keyed
by the widths of the values they mention, and a change of width would invalidate them.
*)

(** A verdict holds at the representation [k]. *)
Definition valid_at (k : rep) (v : verdict) : Prop :=
  forall st, (forall g, In g (fst v) -> beval_at k st g = true) -> beval_at k st (snd v) = true.

(** `0 <= x && x <= 200` gives `100 <= x + 100`. *)
Definition offset_verdict : verdict :=
  ([bounds xv 0 200], BLe (ANum 100) (AAdd (AVar xv) (ANum 100))).

(**md
**A verdict read at a width can hold in sixteen bits and fail in eight, while the same verdict read
exactly is valid.**
*)
Theorem wrapped_verdict_goes_stale :
  valid offset_verdict /\ valid_at (Rep false 16) offset_verdict /\ ~ valid_at byte offset_verdict.
Proof.
  split; [| split].
  - intros st H. specialize (H _ (or_introl eq_refl)). cbn in H |- *.
    apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1, H2. apply Z.leb_le. lia.
  - intros st H. specialize (H _ (or_introl eq_refl)). cbn in H |- *.
    apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1, H2. apply Z.leb_le.
    match goal with |- context [(?u + 100) mod ?m] => rewrite (Z.mod_small (u + 100) m) by lia end.
    lia.
  - intros H.
    assert (Hp : forall g, In g (fst offset_verdict) -> beval_at byte (fun _ => 200) g = true)
      by (intros g [<- | []]; vm_compute; reflexivity).
    specialize (H _ Hp). vm_compute in H. discriminate H.
Qed.

(**md
**A verdict valid in exact arithmetic holds in every representation that covers it.**

So a verdict settled once is reused after any change of width, with no new proof. The only work a
change of width asks for is `bfits`: one pass over each premise and the obligation, from the
ranges the facts give, with no solver.

- [v:] a verdict valid in exact arithmetic.
- [k:] the representation it is now computed in.
- [R:] the known ranges.
*)
Theorem exact_verdict_survives_resizing (v : verdict) (k : rep) (R : renv) (st : state) :
  valid v -> sane k -> in_env R st ->
  (forall g, In g (fst v) -> bfits (held k) R g = true) -> bfits (held k) R (snd v) = true ->
  (forall g, In g (fst v) -> beval_at k st g = true) -> beval_at k st (snd v) = true.
Proof.
  intros Hv Hk HR Hp Hg H. rewrite (realization_is_exact k R st _ Hk HR Hg).
  apply Hv. intros g Hin.
  rewrite <- (realization_is_exact k R st g Hk HR (Hp g Hin)). apply H. exact Hin.
Qed.

(**md ## An edit, recompiled

A program of two functions: `0` sets `x` to `50` and calls `1`, which is `double` from
[Width](Clef.RFC0004.Width.html). Every other function does nothing. The program is verified once.
Then the body of `double` is rewritten as `out <- 2 * x`, keeping its contract, and only `double`
is elaborated again. Then the contract of `double` is loosened to `0 <= x && x <= 120`, and
`double` and its one caller are elaborated again.
*)

(** `x := 50; double ()`, with `double` the function `1`. *)
Definition caller_body : stmt := SSeq (SAssign xv (ANum 50)) (SCall 1).

Definition caller : fdecl := Fdecl caller_body BTrue BTrue [xv; outv].

(** A function that does nothing. *)
Definition idle_decl : fdecl := Fdecl SSkip BTrue BTrue [].

Definition app (d : fdecl) : program :=
  fun f => match f with 0%nat => caller | 1%nat => d | _ => idle_decl end.

Definition app_bodies (b : stmt) : nat -> stmt :=
  fun f => match f with 0%nat => caller_body | 1%nat => b | _ => SSkip end.

(** `out <- 2 * x`, where `out` is a byte. *)
Definition double_body' : stmt := boundary_write outv byte (AMul (ANum 2) (AVar xv)).

(** `double` with its body rewritten. *)
Definition double' : fdecl := Fdecl double_body' double_pre BTrue [outv].

(** `double` with its contract loosened. *)
Definition double_loose : fdecl := Fdecl double_body (bounds xv 0 120) BTrue [outv].

Lemma app_verified : verified bound_prover Reject (app double) (app_bodies double_body).
Proof. intros [| [| f]]; vm_compute; reflexivity. Qed.

Lemma app_differ (d d' : fdecl) : differ_only_at 1 (app d) (app d').
Proof. intros [| [| h]] H; [reflexivity | contradiction H; reflexivity | reflexivity]. Qed.

(**md
**An edit to the body of `double` is recompiled by elaborating `double` alone.**

The edited program is verified with the caller's stored body, which was not elaborated again.
*)
Theorem body_edit_recompiles_one_function :
  elab_fun bound_prover Reject (app double') 1 = Some double_body' /\
  verified bound_prover Reject (app double')
    (fun f => if Nat.eqb f 1 then double_body' else app_bodies double_body f).
Proof.
  assert (E : elab_fun bound_prover Reject (app double') 1 = Some double_body')
    by (vm_compute; reflexivity).
  split; [exact E |].
  apply (recompiling_one_body_suffices bound_prover Reject (app double) (app double')
           (app_bodies double_body) 1 double_body' app_verified (app_differ _ _) eq_refl E).
Qed.

(**md
**An edit to the contract of `double` is recompiled by elaborating `double` and its caller.**

Both elaborate to the bodies stored before the edit, since `2 * 120` is still a byte and `50` still
meets the requirement. No other function is elaborated again.
*)
Theorem contract_edit_recompiles_its_callers :
  affected (app double) 1 0 /\
  verified bound_prover Reject (app double_loose) (app_bodies double_body).
Proof.
  split; [right; left; reflexivity |].
  apply (recompiling_the_affected_functions_suffices bound_prover Reject (app double)
           (app double_loose) (app_bodies double_body) (app_bodies double_body) 1
           app_verified (app_differ _ _)); [| reflexivity].
  intros f [-> | Hin]; [vm_compute; reflexivity |].
  destruct f as [| [| f]]; [vm_compute; reflexivity | vm_compute; reflexivity |].
  simpl in Hin. contradiction.
Qed.
