From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From Clef Require Import RFC0004.Language.
Open Scope Z_scope.

(**md # Inference

A function's requirement can be declared with `require`, or inferred from its body as the weakest
condition on the entry state under which no run of the body goes `Wrong`. This module computes that
condition for bodies without loops or calls, proves that it is sound and that it is the weakest,
and weighs inferring against declaring.

Three costs decide it.

- **What the requirement says.** An inferred requirement is what the body needs. A declared one is
  what the programmer means, and it may reject callers the body would serve. Neither can be
  recovered from the other.
- **Compiler storage.** An inferred requirement copies the condition after a branch into both arms.
  Written out as a tree it doubles with every branch. Stored as a graph that keeps equal
  sub-expressions once, as the PSG does, it grows by a constant per branch.
- **Compiler work.** A stored requirement, declared or inferred, is substituted at each call site.
  Reanalysing the body at every call site instead pays for the whole analysis each time.

A loop needs an invariant and a call needs a contract, so neither is inferred here: their inferred
requirement is `false`, which is sound and useless, and the cue for a declaration.
*)

(**md ## The inferred requirement *)

(** The weakest requirement of a statement for a condition after it, computed backwards over its
    syntax. A failing `assert` traps, which is defined behaviour, so it adds only an implication.
    - [c:] the statement.
    - [Q:] the condition that must hold after it. *)
Fixpoint wp (c : stmt) (Q : bexp) : bexp :=
  match c with
  | SSkip => Q
  | SAssign x a => bsubst x a Q
  | SPrim x r a => BAnd r (bsubst x a Q)
  | SSeq c1 c2 => wp c1 (wp c2 Q)
  | SIf b c1 c2 => BAnd (BImp b (wp c1 Q)) (BImp (BNot b) (wp c2 Q))
  | SProve b => BAnd b Q
  | SAssert b => BImp b Q
  | SWhile _ _ _ | SCall _ => BFalse
  end.

(** A statement with no loop and no call. Its requirement can be inferred without a declaration. *)
Fixpoint loop_free (c : stmt) : bool :=
  match c with
  | SWhile _ _ _ | SCall _ => false
  | SSeq c1 c2 | SIf _ c1 c2 => loop_free c1 && loop_free c2
  | _ => true
  end.

(** Every run of a statement from a state avoids `Wrong`, and every run that ends normally ends in
    a state where a condition holds.
    - [st:] the state the runs start from.
    - [Q:] the condition at the end. *)
Definition safe (P : program) (c : stmt) (st : state) (Q : bexp) : Prop :=
  forall o n, exec P c st o n -> o <> Wrong /\ forall st', o = Done st' -> beval st' Q = true.

Lemma wp_sound_exec (P : program) (c : stmt) (st : state) (o : outcome) (n : nat) :
  exec P c st o n -> forall Q, beval st (wp c Q) = true ->
  o <> Wrong /\ forall st', o = Done st' -> beval st' Q = true.
Proof.
  intros H. induction H; intros Q HQ; simpl in HQ; unfold BImp in HQ; simpl in HQ.
  - split; [discriminate | intros st' E; injection E as <-; exact HQ].
  - split; [discriminate | intros st' E; injection E as <-; rewrite <- bsubst_correct; exact HQ].
  - apply andb_prop in HQ as [_ HQ].
    split; [discriminate | intros st' E; injection E as <-; rewrite <- bsubst_correct; exact HQ].
  - apply andb_prop in HQ as [HR _]. congruence.
  - destruct (IHexec1 (wp c2 Q) HQ) as [_ H1]. apply IHexec2. apply H1. reflexivity.
  - destruct (IHexec (wp c2 Q) HQ) as [H1 _].
    split; [exact H1 | intros st' E; subst; contradiction].
  - rewrite H in HQ. simpl in HQ. rewrite andb_true_r in HQ. apply IHexec. exact HQ.
  - rewrite H in HQ. simpl in HQ. apply IHexec. exact HQ.
  - discriminate.
  - discriminate.
  - discriminate.
  - apply andb_prop in HQ as [_ HQ].
    split; [discriminate | intros st' E; injection E as <-; exact HQ].
  - apply andb_prop in HQ as [HB _]. congruence.
  - rewrite H in HQ. simpl in HQ.
    split; [discriminate | intros st' E; injection E as <-; exact HQ].
  - split; discriminate.
  - discriminate.
  - discriminate.
  - discriminate.
  - discriminate.
Qed.

(**md
**The inferred requirement is sound.**

A caller that establishes the inferred requirement gets a run that never goes `Wrong`, and that
ends, if it ends normally, in a state where the condition after the body holds. This holds for every
statement: for a loop or a call the inferred requirement is `false`, which no caller establishes.
*)
Theorem inferred_requirement_sound (P : program) (c : stmt) (Q : bexp) (st : state)
    (o : outcome) (n : nat) :
  beval st (wp c Q) = true -> exec P c st o n ->
  o <> Wrong /\ forall st', o = Done st' -> beval st' Q = true.
Proof.
  intros HQ H. exact (wp_sound_exec P c st o n H Q HQ).
Qed.

(**md
**The inferred requirement is the weakest.**

For a body with no loop and no call, every state from which the body is safe satisfies the inferred
requirement. No caller is rejected that the body would serve. Inference therefore costs callers
nothing in strength: what it costs is the storage of the requirement, weighed below.
*)
Theorem inferred_requirement_weakest (P : program) (c : stmt) (Q : bexp) (st : state) :
  loop_free c = true -> safe P c st Q -> beval st (wp c Q) = true.
Proof.
  revert st Q.
  induction c as [| x a | x r a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | b inv c IH | b | b | f];
    intros st Q LF HS; simpl in LF |- *; try discriminate.
  - destruct (HS _ _ (XSkip P st)) as [_ H]. apply H. reflexivity.
  - rewrite bsubst_correct. destruct (HS _ _ (XAssign P st x a)) as [_ H]. apply H. reflexivity.
  - destruct (beval st r) eqn:R.
    + simpl. rewrite bsubst_correct. destruct (HS _ _ (XPrim P st x r a R)) as [_ H].
      apply H. reflexivity.
    + destruct (HS _ _ (XPrimWrong P st x r a R)) as [H _]. congruence.
  - apply andb_prop in LF as [L1 L2].
    apply IH1; [exact L1 |]. intros o n H1. destruct o as [st1 | |].
    + split; [discriminate |]. intros st' E. injection E as E. subst st'.
      apply IH2; [exact L2 |]. intros o' n' H2.
      exact (HS _ _ (XSeq P st st1 o' c1 c2 n n' H1 H2)).
    + split; [discriminate | intros st' E; discriminate].
    + destruct (HS _ _ (XSeqStop P st Wrong c1 c2 n H1 I)) as [H _]. congruence.
  - apply andb_prop in LF as [L1 L2]. unfold BImp. simpl.
    destruct (beval st b) eqn:B; simpl.
    + rewrite andb_true_r. apply IH1; [exact L1 |]. intros o n H.
      exact (HS _ _ (XIfTrue P st o b c1 c2 n B H)).
    + apply IH2; [exact L2 |]. intros o n H.
      exact (HS _ _ (XIfFalse P st o b c1 c2 n B H)).
  - destruct (beval st b) eqn:B.
    + simpl. destruct (HS _ _ (XProve P st b B)) as [_ H]. apply H. reflexivity.
    + destruct (HS _ _ (XProveWrong P st b B)) as [H _]. congruence.
  - unfold BImp. simpl. destruct (beval st b) eqn:B; simpl; [| reflexivity].
    destruct (HS _ _ (XAssert P st b B)) as [_ H]. apply H. reflexivity.
Qed.

(** For a body with no loop and no call, the inferred requirement holds exactly where the body is
    safe. *)
Lemma wp_exact (P : program) (c : stmt) (Q : bexp) (st : state) :
  loop_free c = true -> (beval st (wp c Q) = true <-> safe P c st Q).
Proof.
  intros LF. split.
  - intros HQ o n H. exact (inferred_requirement_sound P c Q st o n HQ H).
  - apply inferred_requirement_weakest. exact LF.
Qed.

(**md ## Declared and inferred *)

(**md
**A declared requirement that verifies is at least as strong as the inferred one.**

If the body is safe from every state the declared requirement admits, then the declared requirement
implies the inferred one. A declaration can only reject more callers than inference would. What it
buys in return is that it says what the programmer means, which `declared_requirement_rejects_callers`
shows inference cannot recover.

- [req:] the declared requirement.
*)
Theorem declared_requirement_is_stronger (P : program) (c : stmt) (Q req : bexp) :
  loop_free c = true ->
  (forall st, beval st req = true -> safe P c st Q) ->
  forall st, beval st req = true -> beval st (wp c Q) = true.
Proof.
  intros LF H st R. apply (inferred_requirement_weakest P c Q st LF). apply H. exact R.
Qed.

(** The variables of the example: the index, the result and the length of the array. *)
Definition index : var := 0%nat.
Definition result : var := 1%nat.
Definition len : var := 2%nat.

(** The body of `getAt`: an indexing primitive, which requires `0 <= i < len`. *)
Definition getAt_body : stmt :=
  SPrim result (BAnd (BLe (ANum 0) (AVar index)) (BLt (AVar index) (AVar len))) (ANum 0).

(** The requirement the programmer declares: the array has five elements. *)
Definition getAt_declared : bexp := BLt (AVar index) (ANum 5).

(**md
**A declared requirement can reject callers the body would serve, and can fail to cover the body.**

```fsharp
let getAt (a: int[]) (i: int) =
    require (i < 5)     // the intent: a has five elements
    a[i]                // the primitive requires 0 <= i < a.Length
```

The inferred requirement of the body is `0 <= i < len`. It accepts the call with index 7 into an
array of length 10, which the declared requirement rejects. In the other direction, the declared
requirement admits a state in which the body goes `Wrong`, so it does not discharge the body's own
obligation: the compiler must still show `0 <= i < len` inside the body, from the declaration and
whatever else it knows. The declaration is extra information. Inference reads the body and cannot
find the intent in it, and the intent alone does not make the body safe.
*)
Theorem declared_requirement_rejects_callers (P : program) :
  (exists st, beval st (wp getAt_body BTrue) = true /\ beval st getAt_declared = false) /\
  (exists st, beval st getAt_declared = true /\ exec P getAt_body st Wrong 0).
Proof.
  split.
  - exists (update (update (fun _ => 0) index 7) len 10). split; reflexivity.
  - exists (update (update (fun _ => 0) index 3) len 2). split; [reflexivity |].
    apply XPrimWrong. reflexivity.
Qed.

(**md ## The size of an inferred requirement

The inferred requirement of a branch holds the requirement after it twice, once under each arm.
A sequence of branches therefore doubles it at each one. The chain below has branches with empty
arms, so that the growth comes from the branches alone.

```fsharp
if i < 0 then () else ()
if i < 0 then () else ()
// ... k times
```
*)

(** One branch whose arms do nothing. *)
Definition branch : stmt := SIf (BLt (AVar index) (ANum 0)) SSkip SSkip.

(** A chain of branches, one after another.
    - [k:] the number of branches. *)
Fixpoint chain (k : nat) : stmt :=
  match k with
  | O => SSkip
  | S k' => SSeq branch (chain k')
  end.

Lemma bsize_wp_branch (W : bexp) : bsize (wp branch W) = (8 + 2 * bsize W)%nat.
Proof. unfold branch. simpl. lia. Qed.

(**md
**Written as a tree, the inferred requirement doubles with every branch.**

After `k` branches the inferred requirement has at least `2^k` copies of the requirement that
follows them. A compiler that stores inferred requirements as trees, or prints them in an
interface, pays compiler storage exponential in the number of branches of a body.
*)
Theorem inferred_tree_exponential (k : nat) (Q : bexp) :
  (2 ^ k * bsize Q <= bsize (wp (chain k) Q))%nat.
Proof.
  induction k as [| k IH].
  - simpl. lia.
  - change (wp (chain (S k)) Q) with (wp branch (wp (chain k) Q)).
    rewrite bsize_wp_branch. simpl. lia.
Qed.

(** Every Boolean sub-expression of an expression, the expression included. *)
Fixpoint subterms (b : bexp) : list bexp :=
  b :: match b with
       | BNot c => subterms c
       | BAnd c d | BOr c d => subterms c ++ subterms d
       | _ => []
       end.

(** The number of distinct nodes of an expression: its storage when equal sub-expressions are
    stored once, as a graph. *)
Definition dag_size (b : bexp) : nat := length (nodup bexp_eq_dec (subterms b)).

(** The nodes a branch adds above the requirement after it. *)
Definition branch_nodes (W : bexp) : list bexp :=
  let g := BLt (AVar index) (ANum 0) in
  [wp branch W; BOr (BNot g) W; BNot g; g; BOr (BNot (BNot g)) W; BNot (BNot g)].

Lemma subterms_branch (W : bexp) :
  incl (subterms (wp branch W)) (branch_nodes W ++ subterms W).
Proof.
  intros x Hx. unfold branch_nodes. unfold branch in *. simpl in Hx. unfold BImp in Hx.
  simpl in Hx.
  repeat match goal with
         | H : _ \/ _ |- _ => destruct H as [H | H]
         | H : In _ (_ ++ _) |- _ => apply in_app_or in H
         | H : In _ (_ :: _) |- _ => simpl in H
         end;
    try (subst x; simpl; tauto);
    try contradiction;
    apply in_or_app; right; assumption.
Qed.

Lemma dag_size_branch (W : bexp) : (dag_size (wp branch W) <= 6 + dag_size W)%nat.
Proof.
  unfold dag_size.
  assert (L : (length (nodup bexp_eq_dec (subterms (wp branch W)))
               <= length (branch_nodes W ++ nodup bexp_eq_dec (subterms W)))%nat).
  { apply NoDup_incl_length; [apply NoDup_nodup |].
    intros x Hx. apply nodup_In in Hx. apply subterms_branch in Hx.
    apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left; exact Hx |].
    right. apply nodup_In. exact Hx. }
  rewrite length_app in L. exact L.
Qed.

(**md
**Stored as a graph, the inferred requirement grows by a constant per branch.**

When equal sub-expressions are stored once, the two copies of the requirement under a branch are
one node, and a branch adds at most six nodes: the branch condition, its negations, the two
implications and their conjunction. Three of the six are the same at every branch of the chain, so
the bound is generous. Sharing turns the exponential storage of
`inferred_tree_exponential` into linear storage. The price is that every analysis that reads the
requirement must work on a graph, and must not unfold it into a tree.
*)
Theorem inferred_graph_linear (k : nat) (Q : bexp) :
  (dag_size (wp (chain k) Q) <= dag_size Q + 6 * k)%nat.
Proof.
  induction k as [| k IH].
  - simpl. lia.
  - change (wp (chain (S k)) Q) with (wp branch (wp (chain k) Q)).
    pose proof (dag_size_branch (wp (chain k) Q)). lia.
Qed.

(**md ## A requirement inside a branch

A `prove` inside a branch is an obligation the body discharges where the branch is taken. If the
same condition were a `require` exported to the caller, the caller would have to discharge
`not g || p`, where `g` is the branch condition. The caller often does not know `g`, which is a fact
about the body. This is the argument for keeping `require` at the head of a function, where it is a
plain condition on the arguments, and writing `prove` inside branches.
*)

(**md
**A requirement written inside a branch is exported as an implication.**

For a body that proves `p` in one arm of a branch on `g`, the body is safe from a state exactly
when `g` implies `p` there, and each arm is safe where it is taken.

- [g:] the branch condition.
- [p:] the condition proved in the first arm.
*)
Theorem branch_requirement_is_implication (P : program) (g p : bexp) (c1 c2 : stmt) (Q : bexp)
    (st : state) :
  loop_free c1 = true -> loop_free c2 = true ->
  (safe P (SIf g (SSeq (SProve p) c1) c2) st Q <->
   beval st (BImp g p) = true /\
   (beval st g = true -> safe P c1 st Q) /\
   (beval st g = false -> safe P c2 st Q)).
Proof.
  intros L1 L2.
  rewrite <- (wp_exact P (SIf g (SSeq (SProve p) c1) c2) Q st) by (simpl; rewrite L1, L2; reflexivity).
  rewrite <- (wp_exact P c1 Q st L1), <- (wp_exact P c2 Q st L2).
  simpl. unfold BImp. simpl.
  destruct (beval st g), (beval st p), (beval st (wp c1 Q)), (beval st (wp c2 Q));
    simpl; intuition discriminate.
Qed.

(**md ## Summaries against reanalysis

The costs below are a model of compiler work, not a semantics: `W` is the work of analysing a
callee's body once, and a stored requirement is substituted at each call site at the cost of its
size. A compiler that keeps no summary analyses the body again at each of `s` call sites, for
`s * W`. One that stores the requirement, declared or inferred, analyses the body once and
substitutes the requirement `s` times, for `W + s * R`, and keeps `R` in its storage.
*)

(** The work of reanalysing a callee's body at every call site.
    - [W:] the work of analysing the body once.
    - [sites:] the argument at each call site. *)
Definition reanalysis_cost (W : nat) (sites : list aexp) : nat := (length sites * W)%nat.

(** The work of analysing the body once and substituting its requirement at every call site.
    - [W:] the work of analysing the body once.
    - [x:] the parameter.
    - [req:] the stored requirement.
    - [sites:] the argument at each call site. *)
Definition summary_cost (W : nat) (x : var) (req : bexp) (sites : list aexp) : nat :=
  (W + fold_right (fun e acc => bsize (bsubst x e req) + acc) 0 sites)%nat.

Lemma bsize_bsubst (x : var) (e : aexp) (b : bexp) : bsize (bsubst x e b) = bsize b.
Proof. induction b; simpl; lia. Qed.

Lemma bsize_pos (b : bexp) : (1 <= bsize b)%nat.
Proof. destruct b; simpl; lia. Qed.

Lemma summary_cost_eq (W : nat) (x : var) (req : bexp) (sites : list aexp) :
  summary_cost W x req sites = (W + length sites * bsize req)%nat.
Proof.
  unfold summary_cost. induction sites as [| e sites IH]; simpl; [lia |].
  rewrite bsize_bsubst. lia.
Qed.

(**md
**A stored requirement pays for itself from the second call site.**

With two or more call sites, and a requirement at most half the size of the body's analysis,
storing the requirement costs no more compiler work than reanalysing the body at each site. A
declared requirement is usually small. An inferred one may not be: `inferred_tree_exponential`
shows it can outgrow the body, and then the condition fails unless it is stored as a graph.

- [W:] the work of analysing the body once.
- [req:] the stored requirement.
- [sites:] the argument at each call site.
*)
Theorem stored_contract_pays_from_two_sites (W : nat) (x : var) (req : bexp)
    (sites : list aexp) :
  (2 <= length sites)%nat -> (2 * bsize req <= W)%nat ->
  (summary_cost W x req sites <= reanalysis_cost W sites)%nat.
Proof.
  intros Hs HR. rewrite summary_cost_eq. unfold reanalysis_cost. nia.
Qed.

(**md
**With one call site, a stored requirement costs more than reanalysis.**

A function called once is analysed once either way, and the substitution is extra. A compiler may
therefore inline or reanalyse a function with a single caller and keep no summary for it.

- [W:] the work of analysing the body once.
- [req:] the stored requirement.
- [e:] the argument at the one call site.
*)
Theorem stored_contract_single_site_costs_more (W : nat) (x : var) (req : bexp) (e : aexp) :
  (reanalysis_cost W [e] < summary_cost W x req [e])%nat.
Proof.
  rewrite summary_cost_eq. unfold reanalysis_cost. simpl. pose proof (bsize_pos req). lia.
Qed.
