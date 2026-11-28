From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

(**md # Language

The model every other module of this RFC shares. It is a small imperative language over integer
variables, chosen because every idea the RFC weighs needs only these parts:

- a *primitive operation* that is defined only where its requirement holds, such as `a[i]`, which
  requires `0 <= i < a.Length`, or `x / y`, which requires `y <> 0`;
- a *proof obligation* `prove P`, which the compiler must discharge and which has no run-time form;
- an *executable check* `assert P`, which tests `P` when it runs and traps when `P` is false;
- a loop that carries a declared invariant, and a call to a function that carries a declared
  contract: `require`, `ensure`, and the variables it may modify.

The semantics counts one thing as cost: the number of checks a run executes. That is the
instruction count the RFC asks about at run time. The other three costs, the work and storage of
the compiler and the storage of the emitted program, are measured on the syntax in the modules
that need them.

The model is not Clef. It has no types, no values other than integers, no closures and no heap.
Arguments are passed in variables that caller and callee share, so a call needs no substitution.
[Discussion](Clef.RFC0004.Discussion.html) lists what this leaves out.
*)

(**md ## States *)

(** A variable is named by a number. *)
Definition var := nat.

(** A state gives every variable a value. *)
Definition state := var -> Z.

(** The state that differs from another only at one variable.
    - [st:] the state before.
    - [x:] the variable written.
    - [v:] its new value. *)
Definition update (st : state) (x : var) (v : Z) : state :=
  fun y => if Nat.eqb y x then v else st y.

(**md ## Expressions

Arithmetic and Boolean expressions are pure and total: evaluating one cannot fail, loop or change
the state. Contract expressions in this RFC are drawn from this language, which is the restriction
[Purity](Clef.RFC0004.Purity.html) argues for.

Division here is Rocq's total division, in which `x / 0` is `0`. That is not what division means in
Clef, where a zero divisor is an error. The elaborator reasons in this total reading.
[Definedness](Clef.RFC0004.Definedness.html) gives the partial reading, in which a division by zero
has no value. It proves that reasoning in the total reading is sound for the partial one when every
expression a program contains is defined, and that it is not sound without that rule.
*)

Inductive aexp : Type :=
| ANum (n : Z)
| AVar (x : var)
| AAdd (a b : aexp)
| ASub (a b : aexp)
| AMul (a b : aexp)
| ADiv (a b : aexp).

Inductive bexp : Type :=
| BTrue
| BFalse
| BEq (a b : aexp)
| BLe (a b : aexp)
| BLt (a b : aexp)
| BNot (b : bexp)
| BAnd (b c : bexp)
| BOr (b c : bexp).

(** The value of an arithmetic expression in a state. *)
Fixpoint aeval (st : state) (a : aexp) : Z :=
  match a with
  | ANum n => n
  | AVar x => st x
  | AAdd a b => aeval st a + aeval st b
  | ASub a b => aeval st a - aeval st b
  | AMul a b => aeval st a * aeval st b
  | ADiv a b => aeval st a / aeval st b
  end.

(** The value of a Boolean expression in a state. *)
Fixpoint beval (st : state) (b : bexp) : bool :=
  match b with
  | BTrue => true
  | BFalse => false
  | BEq a c => Z.eqb (aeval st a) (aeval st c)
  | BLe a c => Z.leb (aeval st a) (aeval st c)
  | BLt a c => Z.ltb (aeval st a) (aeval st c)
  | BNot b => negb (beval st b)
  | BAnd b c => beval st b && beval st c
  | BOr b c => beval st b || beval st c
  end.

(** The implication `b -> c`, written with the connectives of the language. *)
Definition BImp (b c : bexp) : bexp := BOr (BNot b) c.

(**md ## Footprints

The variables an expression reads. A fact about a state survives a write to every variable it does
not read, which is what lets the compiler keep facts across code that does not touch them.
*)

Fixpoint avars (a : aexp) : list var :=
  match a with
  | ANum _ => []
  | AVar x => [x]
  | AAdd a b | ASub a b | AMul a b | ADiv a b => avars a ++ avars b
  end.

Fixpoint bvars (b : bexp) : list var :=
  match b with
  | BTrue | BFalse => []
  | BEq a c | BLe a c | BLt a c => avars a ++ avars c
  | BNot b => bvars b
  | BAnd b c | BOr b c => bvars b ++ bvars c
  end.

(** Whether a Boolean expression reads a variable. *)
Definition mentions (x : var) (b : bexp) : bool := existsb (Nat.eqb x) (bvars b).

(** Whether an arithmetic expression reads a variable. *)
Definition amentions (x : var) (a : aexp) : bool := existsb (Nat.eqb x) (avars a).

(** A closed expression reads no variable. *)
Definition closed (b : bexp) : bool :=
  match bvars b with [] => true | _ => false end.

Lemma aeval_agree (st st' : state) (a : aexp) :
  (forall y, In y (avars a) -> st y = st' y) -> aeval st a = aeval st' a.
Proof.
  induction a; simpl; intros H; try reflexivity;
    try (rewrite IHa1, IHa2 by (intros y Hy; apply H; apply in_or_app; auto); reflexivity).
  apply H; auto.
Qed.

Lemma beval_agree (st st' : state) (b : bexp) :
  (forall y, In y (bvars b) -> st y = st' y) -> beval st b = beval st' b.
Proof.
  induction b; simpl; intros H; try reflexivity;
    try (rewrite (aeval_agree st st' a), (aeval_agree st st' b)
           by (intros y Hy; apply H; apply in_or_app; auto); reflexivity).
  - rewrite IHb by auto. reflexivity.
  - rewrite IHb1, IHb2 by (intros y Hy; apply H; apply in_or_app; auto). reflexivity.
  - rewrite IHb1, IHb2 by (intros y Hy; apply H; apply in_or_app; auto). reflexivity.
Qed.

Lemma mentions_false (x : var) (b : bexp) : mentions x b = false -> ~ In x (bvars b).
Proof.
  unfold mentions. intros H Hin.
  assert (existsb (Nat.eqb x) (bvars b) = true) as Ht.
  { apply existsb_exists. exists x. split; auto. apply Nat.eqb_refl. }
  congruence.
Qed.

Lemma amentions_false (x : var) (a : aexp) : amentions x a = false -> ~ In x (avars a).
Proof.
  unfold amentions. intros H Hin.
  assert (existsb (Nat.eqb x) (avars a) = true) as Ht.
  { apply existsb_exists. exists x. split; auto. apply Nat.eqb_refl. }
  congruence.
Qed.

(** A write to a variable an expression does not read leaves its value alone. *)
Lemma beval_update_other (st : state) (x : var) (v : Z) (b : bexp) :
  mentions x b = false -> beval (update st x v) b = beval st b.
Proof.
  intros H. apply beval_agree. intros y Hy. unfold update.
  destruct (Nat.eqb y x) eqn:E; auto.
  apply Nat.eqb_eq in E. subst. exfalso. apply (mentions_false x b H Hy).
Qed.

Lemma aeval_update_other (st : state) (x : var) (v : Z) (a : aexp) :
  amentions x a = false -> aeval (update st x v) a = aeval st a.
Proof.
  intros H. apply aeval_agree. intros y Hy. unfold update.
  destruct (Nat.eqb y x) eqn:E; auto.
  apply Nat.eqb_eq in E. subst. exfalso. apply (amentions_false x a H Hy).
Qed.

(** A closed expression has the same value in every state. *)
Lemma closed_beval (b : bexp) (st st' : state) :
  closed b = true -> beval st b = beval st' b.
Proof.
  unfold closed. intros H. apply beval_agree. intros y Hy.
  destruct (bvars b); [contradiction | discriminate].
Qed.

(**md ## Substitution

Putting an expression in place of a variable. A requirement stated over a parameter becomes the
obligation at a call site by substitution, and a requirement inferred backwards over an assignment
is computed by it.
*)

Fixpoint asubst (x : var) (e : aexp) (a : aexp) : aexp :=
  match a with
  | ANum n => ANum n
  | AVar y => if Nat.eqb y x then e else AVar y
  | AAdd a b => AAdd (asubst x e a) (asubst x e b)
  | ASub a b => ASub (asubst x e a) (asubst x e b)
  | AMul a b => AMul (asubst x e a) (asubst x e b)
  | ADiv a b => ADiv (asubst x e a) (asubst x e b)
  end.

Fixpoint bsubst (x : var) (e : aexp) (b : bexp) : bexp :=
  match b with
  | BTrue => BTrue
  | BFalse => BFalse
  | BEq a c => BEq (asubst x e a) (asubst x e c)
  | BLe a c => BLe (asubst x e a) (asubst x e c)
  | BLt a c => BLt (asubst x e a) (asubst x e c)
  | BNot b => BNot (bsubst x e b)
  | BAnd b c => BAnd (bsubst x e b) (bsubst x e c)
  | BOr b c => BOr (bsubst x e b) (bsubst x e c)
  end.

Lemma asubst_correct (st : state) (x : var) (e a : aexp) :
  aeval st (asubst x e a) = aeval (update st x (aeval st e)) a.
Proof.
  induction a; simpl; try rewrite IHa1, IHa2; try reflexivity.
  unfold update. destruct (Nat.eqb x0 x); reflexivity.
Qed.

(** Evaluating a substituted expression is evaluating the original after the write. *)
Lemma bsubst_correct (st : state) (x : var) (e : aexp) (b : bexp) :
  beval st (bsubst x e b) = beval (update st x (aeval st e)) b.
Proof.
  induction b; simpl; try rewrite !asubst_correct; try rewrite IHb; try rewrite IHb1, IHb2;
    reflexivity.
Qed.

(**md ## Decidable equality

The compiler compares facts by their syntax. Two facts written the same way are the same fact.
*)

Lemma aexp_eq_dec (a b : aexp) : {a = b} + {a <> b}.
Proof. decide equality; first [apply Z.eq_dec | apply Nat.eq_dec]. Defined.

Lemma bexp_eq_dec (a b : bexp) : {a = b} + {a <> b}.
Proof. decide equality; apply aexp_eq_dec. Defined.

Definition bexp_eqb (a b : bexp) : bool := if bexp_eq_dec a b then true else false.

Lemma bexp_eqb_true (a b : bexp) : bexp_eqb a b = true <-> a = b.
Proof. unfold bexp_eqb. destruct (bexp_eq_dec a b); split; congruence. Qed.

(**md ## Facts

A fact is a Boolean expression the compiler knows to be true at a program point. A list of facts
holds in a state when each of them does.
*)

Definition holds (st : state) (G : list bexp) : Prop := forall g, In g G -> beval st g = true.

Lemma holds_nil (st : state) : holds st [].
Proof. intros g []. Qed.

Lemma holds_cons (st : state) (g : bexp) (G : list bexp) :
  holds st (g :: G) <-> beval st g = true /\ holds st G.
Proof.
  split.
  - intros H. split; [apply H; left; auto | intros h Hh; apply H; right; auto].
  - intros [H1 H2] h [<- | Hh]; auto.
Qed.

Lemma holds_app (st : state) (G1 G2 : list bexp) :
  holds st (G1 ++ G2) <-> holds st G1 /\ holds st G2.
Proof.
  split.
  - intros H. split; intros g Hg; apply H; apply in_or_app; auto.
  - intros [H1 H2] g Hg. apply in_app_or in Hg as [Hg | Hg]; auto.
Qed.

Lemma holds_filter (st : state) (p : bexp -> bool) (G : list bexp) :
  holds st G -> holds st (filter p G).
Proof. intros H g Hg. apply filter_In in Hg as [Hg _]. auto. Qed.

(**md ## Statements and functions

`SPrim x r a` is a primitive operation: it requires `r`, and when `r` holds it writes the value of
`a` to `x`. The list of primitive operations a compiler knows, each with its requirement, is the
table of rules the RFC starts from (index, divide, read, write). One constructor stands for all of
them, since only the requirement matters here.
*)

Inductive stmt : Type :=
| SSkip
| SAssign (x : var) (a : aexp)
| SPrim (x : var) (r : bexp) (a : aexp)
| SSeq (c1 c2 : stmt)
| SIf (b : bexp) (c1 c2 : stmt)
| SWhile (b : bexp) (inv : bexp) (c : stmt)
| SProve (b : bexp)
| SAssert (b : bexp)
| SCall (f : nat).

(** A function: its body and its contract. [pre] is what `require` declares, [post] what `ensure`
    declares, and [modifies] the variables a call may write. *)
Record fdecl : Type := Fdecl {
  body : stmt;
  pre : bexp;
  post : bexp;
  modifies : list var
}.

(** A program gives every function name its declaration. *)
Definition program := nat -> fdecl.

(** The variables a statement may write. A call may write what its callee declares. *)
Fixpoint assigned (P : program) (c : stmt) : list var :=
  match c with
  | SAssign x _ | SPrim x _ _ => [x]
  | SSeq c1 c2 | SIf _ c1 c2 => assigned P c1 ++ assigned P c2
  | SWhile _ _ c => assigned P c
  | SCall f => modifies (P f)
  | SSkip | SProve _ | SAssert _ => []
  end.

(** A program is framed when no body writes a variable its contract does not list. *)
Definition framed (P : program) : Prop :=
  forall f y, In y (assigned P (body (P f))) -> In y (modifies (P f)).

(**md ## Semantics

A run ends in one of three ways. `Done` is a normal end. `Trap` is the defined failure of an
executable check. `Wrong` is a primitive operation run outside its requirement, or a contract
broken: behaviour the language does not define. The purpose of every analysis in this RFC is to
show that `Wrong` cannot happen, and to pay as little as possible for showing it.

A contract is part of the meaning of a call. A call whose `require` is false, or whose body returns
with its `ensure` false, goes `Wrong`. A program whose contracts are erased has `true` in their
place, which is how [Elaboration](Clef.RFC0004.Elaboration.html) states that a contract has no
run-time form.
*)

Inductive outcome : Type :=
| Done (st : state)
| Trap
| Wrong.

(** An outcome that ends a run early. *)
Definition stops (o : outcome) : Prop :=
  match o with Done _ => False | _ => True end.

(** [exec P c st o n]: the statement [c] run from [st] in program [P] ends in [o], having executed
    [n] checks. *)
Inductive exec (P : program) : stmt -> state -> outcome -> nat -> Prop :=
| XSkip st :
    exec P SSkip st (Done st) 0
| XAssign st x a :
    exec P (SAssign x a) st (Done (update st x (aeval st a))) 0
| XPrim st x r a :
    beval st r = true ->
    exec P (SPrim x r a) st (Done (update st x (aeval st a))) 0
| XPrimWrong st x r a :
    beval st r = false ->
    exec P (SPrim x r a) st Wrong 0
| XSeq st st1 o c1 c2 n1 n2 :
    exec P c1 st (Done st1) n1 -> exec P c2 st1 o n2 ->
    exec P (SSeq c1 c2) st o (n1 + n2)
| XSeqStop st o c1 c2 n :
    exec P c1 st o n -> stops o ->
    exec P (SSeq c1 c2) st o n
| XIfTrue st o b c1 c2 n :
    beval st b = true -> exec P c1 st o n ->
    exec P (SIf b c1 c2) st o n
| XIfFalse st o b c1 c2 n :
    beval st b = false -> exec P c2 st o n ->
    exec P (SIf b c1 c2) st o n
| XWhileEnd st b inv c :
    beval st b = false ->
    exec P (SWhile b inv c) st (Done st) 0
| XWhileLoop st st1 o b inv c n1 n2 :
    beval st b = true -> exec P c st (Done st1) n1 ->
    exec P (SWhile b inv c) st1 o n2 ->
    exec P (SWhile b inv c) st o (n1 + n2)
| XWhileStop st o b inv c n :
    beval st b = true -> exec P c st o n -> stops o ->
    exec P (SWhile b inv c) st o n
| XProve st b :
    beval st b = true ->
    exec P (SProve b) st (Done st) 0
| XProveWrong st b :
    beval st b = false ->
    exec P (SProve b) st Wrong 0
| XAssert st b :
    beval st b = true ->
    exec P (SAssert b) st (Done st) 1
| XAssertTrap st b :
    beval st b = false ->
    exec P (SAssert b) st Trap 1
| XCallWrong st f :
    beval st (pre (P f)) = false ->
    exec P (SCall f) st Wrong 0
| XCall st st' f n :
    beval st (pre (P f)) = true -> exec P (body (P f)) st (Done st') n ->
    beval st' (post (P f)) = true ->
    exec P (SCall f) st (Done st') n
| XCallBroken st st' f n :
    beval st (pre (P f)) = true -> exec P (body (P f)) st (Done st') n ->
    beval st' (post (P f)) = false ->
    exec P (SCall f) st Wrong n
| XCallStop st o f n :
    beval st (pre (P f)) = true -> exec P (body (P f)) st o n -> stops o ->
    exec P (SCall f) st o n.

(**md ## Frames

A run of a framed program writes only what its statement may write. Every fact about the other
variables survives it. This is the property a `modifies` clause buys.
*)

Lemma exec_frame (P : program) (c : stmt) (st : state) (o : outcome) (n : nat) :
  framed P -> exec P c st o n ->
  forall st', o = Done st' -> forall y, ~ In y (assigned P c) -> st' y = st y.
Proof.
  intros HF H. induction H; intros st'' Ho y Hy;
    try discriminate Ho;
    try (inversion Ho; subst; simpl in *; contradiction);
    inversion Ho; subst; simpl in *; try reflexivity.
  all: try solve [unfold update; destruct (Nat.eqb y x) eqn:E; auto;
                  apply Nat.eqb_eq in E; subst; exfalso; apply Hy; left; auto].
  all: try solve [rewrite (IHexec2 st'' eq_refl y), (IHexec1 st1 eq_refl y); auto;
                  intros Hin; apply Hy; apply in_or_app; auto].
  all: try solve [apply (IHexec _ eq_refl); intros Hin; apply Hy; apply in_or_app; auto].
  all: try solve [apply (IHexec _ eq_refl); intros Hin; apply Hy; apply (HF f y Hin)].
Qed.

(** Facts that read no variable a run writes hold after it when they held before. *)
Lemma holds_after_frame (P : program) (c : stmt) (st st' : state) (n : nat) (G : list bexp) :
  framed P -> exec P c st (Done st') n -> holds st G ->
  (forall g, In g G -> forall y, In y (assigned P c) -> mentions y g = false) ->
  holds st' G.
Proof.
  intros HF H HG Hfoot g Hg.
  rewrite <- (HG g Hg). apply beval_agree. intros y Hy.
  apply (exec_frame P c st (Done st') n HF H st' eq_refl y).
  intros Hin. pose proof (Hfoot g Hg y Hin) as Hm. apply (mentions_false y g Hm Hy).
Qed.

(**md ## Costs measured on the syntax

The number of executable checks a statement contains is the storage the emitted program spends on
checks. The number a run executes is the `n` of `exec`.
*)

Fixpoint checks (c : stmt) : nat :=
  match c with
  | SAssert _ => 1
  | SSeq c1 c2 | SIf _ c1 c2 => checks c1 + checks c2
  | SWhile _ _ c => checks c
  | _ => 0
  end.

(** The number of nodes of a statement: a measure of the storage the emitted program takes. *)
Fixpoint size (c : stmt) : nat :=
  match c with
  | SSeq c1 c2 | SIf _ c1 c2 => S (size c1 + size c2)
  | SWhile _ _ c => S (size c)
  | _ => 1
  end.

(** The number of nodes of a Boolean expression, counted as a tree. *)
Fixpoint bsize (b : bexp) : nat :=
  match b with
  | BTrue | BFalse | BEq _ _ | BLe _ _ | BLt _ _ => 1
  | BNot b => S (bsize b)
  | BAnd b c | BOr b c => S (bsize b + bsize c)
  end.

(**md
A statement with no check, run in a program whose bodies have no check, executes none.
*)
Lemma no_checks_none_run (P : program) (c : stmt) (st : state) (o : outcome) (n : nat) :
  (forall f, checks (body (P f)) = 0%nat) -> checks c = 0%nat -> exec P c st o n -> n = 0%nat.
Proof.
  intros HP Hc H. induction H; simpl in *; try lia; try discriminate;
    try (apply IHexec; auto; lia);
    try (rewrite IHexec1, IHexec2; auto; lia).
Qed.
