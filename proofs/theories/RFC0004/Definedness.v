From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From Clef Require Import RFC0004.Language RFC0004.Elaboration.
Open Scope Z_scope.

(**md # Definedness

A contract may divide. `require (x <> 0 && 10 / x > 2)` is a requirement a program can reasonably
state, and its second half has no value where `x` is zero. The elaborator of
[Elaboration](Clef.RFC0004.Elaboration.html) reasons in the arithmetic of
[Language](Clef.RFC0004.Language.html), where `10 / 0` is `0`. This module asks when that reasoning
is sound for what the program means. It is sound when every expression the program contains is
defined in every state, except the value of a primitive operation, which needs a value only where
the operation's requirement holds. Without that rule it is not sound.

```fsharp
let scale x =
    require (x <> 0 && 10 / x > 2)   // defined: the left operand guards the division
    10 / x

let bad x =
    require (10 / x > 2)             // refused: no value where x = 0
    ...
```

The module has four parts.

- **The partial reading.** `aeval_p` and `beval_p` give an expression its value where it has one,
  and `pexec` is the semantics of [Language](Clef.RFC0004.Language.html) with every expression read
  that way. A run goes wrong where an expression it evaluates has no value. `&&` and `||` evaluate
  their right operand only when the left does not decide them.
- **The rule.** Every condition, check and contract is defined in every state, and the value of a
  primitive operation is defined wherever its requirement holds. Under the rule the two readings
  have the same runs (`defined_programs_agree`), so the central theorems of
  [Elaboration](Clef.RFC0004.Elaboration.html) hold in the partial reading
  (`defined_contracts_never_go_wrong`, `defined_contracts_refine`).
- **Without the rule they fail.** The elaborator emits a check that divides by zero
  (`emitted_check_divides_by_zero`), and constant folding proves a contract that has no value
  (`folding_proves_an_undefined_contract`).
- **Deciding the rule.** One pass over the syntax decides it with no solver
  (`checked_contracts_are_defined`) and refuses some defined contracts
  (`syntactic_rule_is_incomplete`). The definedness condition `bdef` is exactly definedness
  (`definedness_condition_is_exact`), so a prover that settles it settles the rule
  (`proved_definedness_is_definedness`).

The rule is checked once per contract, where the contract is written. It changes nothing the
elaborator does, so it adds no obligation at any use and no check to the emitted program. The
worked example at the end of the module is a function whose requirement divides, elaborated with no
check.
*)

(**md ## The partial reading *)

(** Combining two values, where both exist. *)
Definition lift2 {A : Type} (f : Z -> Z -> A) (u v : option Z) : option A :=
  match u, v with
  | Some u, Some v => Some (f u v)
  | _, _ => None
  end.

(** The value of an arithmetic expression, where it has one. A division by zero has none. *)
Fixpoint aeval_p (st : state) (a : aexp) : option Z :=
  match a with
  | ANum n => Some n
  | AVar x => Some (st x)
  | AAdd a b => lift2 Z.add (aeval_p st a) (aeval_p st b)
  | ASub a b => lift2 Z.sub (aeval_p st a) (aeval_p st b)
  | AMul a b => lift2 Z.mul (aeval_p st a) (aeval_p st b)
  | ADiv a b =>
      match aeval_p st a, aeval_p st b with
      | Some u, Some v => if v =? 0 then None else Some (u / v)
      | _, _ => None
      end
  end.

(** The value of a Boolean expression, where it has one. `&&` and `||` evaluate their second
    operand only when the first does not decide them. *)
Fixpoint beval_p (st : state) (b : bexp) : option bool :=
  match b with
  | BTrue => Some true
  | BFalse => Some false
  | BEq a c => lift2 Z.eqb (aeval_p st a) (aeval_p st c)
  | BLe a c => lift2 Z.leb (aeval_p st a) (aeval_p st c)
  | BLt a c => lift2 Z.ltb (aeval_p st a) (aeval_p st c)
  | BNot b => option_map negb (beval_p st b)
  | BAnd b c =>
      match beval_p st b with
      | Some true => beval_p st c
      | Some false => Some false
      | None => None
      end
  | BOr b c =>
      match beval_p st b with
      | Some true => Some true
      | Some false => beval_p st c
      | None => None
      end
  end.

Lemma lift2_some {A : Type} (f : Z -> Z -> A) (u v : option Z) (w : A) :
  lift2 f u v = Some w -> exists x y, u = Some x /\ v = Some y /\ w = f x y.
Proof.
  unfold lift2. destruct u as [x |]; [| discriminate]. destruct v as [y |]; [| discriminate].
  intros H. injection H as <-. eauto.
Qed.

(** Where an arithmetic expression has a value in the partial reading, it is its total value. *)
Lemma aeval_p_agrees (st : state) (a : aexp) :
  forall v, aeval_p st a = Some v -> v = aeval st a.
Proof.
  induction a as [n | x | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa b IHb];
    intros v H; simpl in H |- *.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - destruct (lift2_some _ _ _ _ H) as [u [w [E1 [E2 ->]]]].
    rewrite (IHa u E1), (IHb w E2). reflexivity.
  - destruct (lift2_some _ _ _ _ H) as [u [w [E1 [E2 ->]]]].
    rewrite (IHa u E1), (IHb w E2). reflexivity.
  - destruct (lift2_some _ _ _ _ H) as [u [w [E1 [E2 ->]]]].
    rewrite (IHa u E1), (IHb w E2). reflexivity.
  - destruct (aeval_p st a) as [u |] eqn:E1; [| discriminate].
    destruct (aeval_p st b) as [w |] eqn:E2; [| discriminate].
    destruct (w =? 0); [discriminate |]. injection H as <-.
    rewrite (IHa u eq_refl), (IHb w eq_refl). reflexivity.
Qed.

(** Where a Boolean expression has a value in the partial reading, it is its total value. *)
Lemma beval_p_agrees (st : state) (b : bexp) :
  forall v, beval_p st b = Some v -> v = beval st b.
Proof.
  induction b as [| | a c | a c | a c | b IHb | b IHb c IHc | b IHb c IHc];
    intros v H; simpl in H |- *.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - destruct (lift2_some _ _ _ _ H) as [u [w [E1 [E2 ->]]]].
    rewrite <- (aeval_p_agrees st a u E1), <- (aeval_p_agrees st c w E2). reflexivity.
  - destruct (lift2_some _ _ _ _ H) as [u [w [E1 [E2 ->]]]].
    rewrite <- (aeval_p_agrees st a u E1), <- (aeval_p_agrees st c w E2). reflexivity.
  - destruct (lift2_some _ _ _ _ H) as [u [w [E1 [E2 ->]]]].
    rewrite <- (aeval_p_agrees st a u E1), <- (aeval_p_agrees st c w E2). reflexivity.
  - destruct (beval_p st b) as [u |] eqn:E; [| discriminate].
    injection H as <-. rewrite <- (IHb u eq_refl). reflexivity.
  - destruct (beval_p st b) as [[|] |] eqn:E; [| | discriminate].
    + rewrite <- (IHb true eq_refl). apply IHc. exact H.
    + injection H as <-. rewrite <- (IHb false eq_refl). reflexivity.
  - destruct (beval_p st b) as [[|] |] eqn:E; [| | discriminate].
    + injection H as <-. rewrite <- (IHb true eq_refl). reflexivity.
    + rewrite <- (IHb false eq_refl). apply IHc. exact H.
Qed.

(** An arithmetic expression with a value in every state. *)
Definition adefined (a : aexp) : Prop := forall st, aeval_p st a <> None.

(** A Boolean expression with a value in every state. *)
Definition defined (b : bexp) : Prop := forall st, beval_p st b <> None.

Lemma aeval_p_value (st : state) (a : aexp) :
  aeval_p st a <> None -> aeval_p st a = Some (aeval st a).
Proof.
  intros H. destruct (aeval_p st a) as [v |] eqn:E; [| contradiction].
  rewrite (aeval_p_agrees st a v E). reflexivity.
Qed.

Lemma beval_p_value (st : state) (b : bexp) :
  beval_p st b <> None -> beval_p st b = Some (beval st b).
Proof.
  intros H. destruct (beval_p st b) as [v |] eqn:E; [| contradiction].
  rewrite (beval_p_agrees st b v E). reflexivity.
Qed.

(**md ## Running in the partial reading

`pexec` is `exec` of [Language](Clef.RFC0004.Language.html) with every expression read partially.
Where `exec` tests `beval st b = true`, `pexec` tests `beval_p st b = Some true`. A requirement, a
`prove` or a contract with no value is not met, and goes wrong as a false one does. A condition, a
check or an assigned value with no value goes wrong where it is evaluated.
*)

Inductive pexec (P : program) : stmt -> state -> outcome -> nat -> Prop :=
| PSkip st :
    pexec P SSkip st (Done st) 0
| PAssign st x a v :
    aeval_p st a = Some v -> pexec P (SAssign x a) st (Done (update st x v)) 0
| PAssignUndefined st x a :
    aeval_p st a = None -> pexec P (SAssign x a) st Wrong 0
| PPrim st x r a v :
    beval_p st r = Some true -> aeval_p st a = Some v ->
    pexec P (SPrim x r a) st (Done (update st x v)) 0
| PPrimWrong st x r a :
    beval_p st r <> Some true -> pexec P (SPrim x r a) st Wrong 0
| PPrimUndefined st x r a :
    beval_p st r = Some true -> aeval_p st a = None -> pexec P (SPrim x r a) st Wrong 0
| PSeq st st1 o c1 c2 n1 n2 :
    pexec P c1 st (Done st1) n1 -> pexec P c2 st1 o n2 ->
    pexec P (SSeq c1 c2) st o (n1 + n2)
| PSeqStop st o c1 c2 n :
    pexec P c1 st o n -> stops o -> pexec P (SSeq c1 c2) st o n
| PIfTrue st o b c1 c2 n :
    beval_p st b = Some true -> pexec P c1 st o n -> pexec P (SIf b c1 c2) st o n
| PIfFalse st o b c1 c2 n :
    beval_p st b = Some false -> pexec P c2 st o n -> pexec P (SIf b c1 c2) st o n
| PIfUndefined st b c1 c2 :
    beval_p st b = None -> pexec P (SIf b c1 c2) st Wrong 0
| PWhileEnd st b inv c :
    beval_p st b = Some false -> pexec P (SWhile b inv c) st (Done st) 0
| PWhileLoop st st1 o b inv c n1 n2 :
    beval_p st b = Some true -> pexec P c st (Done st1) n1 ->
    pexec P (SWhile b inv c) st1 o n2 -> pexec P (SWhile b inv c) st o (n1 + n2)
| PWhileStop st o b inv c n :
    beval_p st b = Some true -> pexec P c st o n -> stops o ->
    pexec P (SWhile b inv c) st o n
| PWhileUndefined st b inv c :
    beval_p st b = None -> pexec P (SWhile b inv c) st Wrong 0
| PProve st b :
    beval_p st b = Some true -> pexec P (SProve b) st (Done st) 0
| PProveWrong st b :
    beval_p st b <> Some true -> pexec P (SProve b) st Wrong 0
| PAssert st b :
    beval_p st b = Some true -> pexec P (SAssert b) st (Done st) 1
| PAssertTrap st b :
    beval_p st b = Some false -> pexec P (SAssert b) st Trap 1
| PAssertUndefined st b :
    beval_p st b = None -> pexec P (SAssert b) st Wrong 1
| PCallWrong st f :
    beval_p st (pre (P f)) <> Some true -> pexec P (SCall f) st Wrong 0
| PCall st st' f n :
    beval_p st (pre (P f)) = Some true -> pexec P (body (P f)) st (Done st') n ->
    beval_p st' (post (P f)) = Some true -> pexec P (SCall f) st (Done st') n
| PCallBroken st st' f n :
    beval_p st (pre (P f)) = Some true -> pexec P (body (P f)) st (Done st') n ->
    beval_p st' (post (P f)) <> Some true -> pexec P (SCall f) st Wrong n
| PCallStop st o f n :
    beval_p st (pre (P f)) = Some true -> pexec P (body (P f)) st o n -> stops o ->
    pexec P (SCall f) st o n.

(**md ## The rule

A statement keeps the rule when every condition, check, `prove`, invariant and assigned value it
contains is defined in every state, and the value of every primitive operation is defined wherever
the operation's requirement holds. A division in code is a primitive operation, as in
[Language](Clef.RFC0004.Language.html): `y := 10 / x` requires `x <> 0`, and has a value wherever
it may run. An invariant is never evaluated, but it is a contract, and the rule asks the same of
every contract.

The rule asks for every state, not only the states where an expression is evaluated. That is
stronger than safety needs, and it is what makes the rule a property of the expression alone. It is
decided once, with no facts, where the expression is written. A rule over the states where an
expression is evaluated would depend on the facts at each use, and would cost an obligation there.
*)

Fixpoint wd (c : stmt) : Prop :=
  match c with
  | SSkip | SCall _ => True
  | SAssign _ a => adefined a
  | SPrim _ r a => defined r /\ forall st, beval st r = true -> aeval_p st a <> None
  | SSeq c1 c2 => wd c1 /\ wd c2
  | SIf b c1 c2 => defined b /\ wd c1 /\ wd c2
  | SWhile b inv c => defined b /\ defined inv /\ wd c
  | SProve b | SAssert b => defined b
  end.

(** Every body keeps the rule, and every `require` and `ensure` is defined. *)
Definition wd_program (P : program) : Prop :=
  forall f, wd (body (P f)) /\ defined (pre (P f)) /\ defined (post (P f)).

Lemma defined_value (b : bexp) (st : state) : defined b -> beval_p st b = Some (beval st b).
Proof. intros H. apply beval_p_value. apply H. Qed.

Lemma defined_not_true (b : bexp) (st : state) :
  defined b -> beval_p st b <> Some true -> beval st b = false.
Proof.
  intros Hd H. rewrite (defined_value b st Hd) in H.
  destruct (beval st b); [exfalso; apply H; reflexivity | reflexivity].
Qed.

Lemma defined_true (b : bexp) (st : state) :
  defined b -> beval_p st b = Some true -> beval st b = true.
Proof. intros Hd H. rewrite (defined_value b st Hd) in H. injection H. auto. Qed.

Lemma defined_false (b : bexp) (st : state) :
  defined b -> beval_p st b = Some false -> beval st b = false.
Proof. intros Hd H. rewrite (defined_value b st Hd) in H. injection H. auto. Qed.

Lemma true_not_false (b : bexp) (st : state) :
  defined b -> beval st b = false -> beval_p st b <> Some true.
Proof. intros Hd H. rewrite (defined_value b st Hd), H. discriminate. Qed.

(** A run in the partial reading of a program that keeps the rule is a run in the total reading. *)
Lemma pexec_exec (P : program) :
  wd_program P -> forall c st o n, pexec P c st o n -> wd c -> exec P c st o n.
Proof.
  intros HP c st o n H. induction H; simpl; intros Hw.
  - apply XSkip.
  - rewrite (aeval_p_agrees st a v H). apply XAssign.
  - exfalso. exact (Hw st H).
  - destruct Hw as [Hr _]. rewrite (aeval_p_agrees st a v H0).
    apply XPrim. apply (defined_true r st Hr H).
  - destruct Hw as [Hr _]. apply XPrimWrong. apply (defined_not_true r st Hr H).
  - destruct Hw as [Hr Ha]. exfalso. apply (Ha st (defined_true r st Hr H)). exact H0.
  - destruct Hw as [H1 H2]. apply (XSeq P st st1 o c1 c2 n1 n2); auto.
  - destruct Hw as [H1 _]. apply XSeqStop; auto.
  - destruct Hw as [Hb [H1 _]]. apply XIfTrue; [apply (defined_true b st Hb H) | auto].
  - destruct Hw as [Hb [_ H2]]. apply XIfFalse; [apply (defined_false b st Hb H) | auto].
  - destruct Hw as [Hb _]. exfalso. exact (Hb st H).
  - destruct Hw as [Hb _]. apply XWhileEnd. apply (defined_false b st Hb H).
  - pose proof Hw as Hw0. destruct Hw0 as [Hb [_ Hc]].
    apply (XWhileLoop P st st1 o b inv c n1 n2); auto. apply (defined_true b st Hb H).
  - destruct Hw as [Hb [_ Hc]]. apply XWhileStop; auto. apply (defined_true b st Hb H).
  - destruct Hw as [Hb _]. exfalso. exact (Hb st H).
  - apply XProve. apply (defined_true b st Hw H).
  - apply XProveWrong. apply (defined_not_true b st Hw H).
  - apply XAssert. apply (defined_true b st Hw H).
  - apply XAssertTrap. apply (defined_false b st Hw H).
  - exfalso. exact (Hw st H).
  - destruct (HP f) as [_ [Hpre _]]. apply XCallWrong. apply (defined_not_true _ st Hpre H).
  - destruct (HP f) as [Hbody [Hpre Hpost]]. apply XCall.
    + apply (defined_true _ st Hpre H).
    + apply IHpexec. exact Hbody.
    + apply (defined_true _ st' Hpost H1).
  - destruct (HP f) as [Hbody [Hpre Hpost]]. apply (XCallBroken P st st' f n).
    + apply (defined_true _ st Hpre H).
    + apply IHpexec. exact Hbody.
    + apply (defined_not_true _ st' Hpost H1).
  - destruct (HP f) as [Hbody [Hpre _]]. apply XCallStop; auto.
    apply (defined_true _ st Hpre H).
Qed.

(** A run in the total reading of a program that keeps the rule is a run in the partial reading. *)
Lemma exec_pexec (P : program) :
  wd_program P -> forall c st o n, exec P c st o n -> wd c -> pexec P c st o n.
Proof.
  intros HP c st o n H. induction H; simpl; intros Hw.
  - apply PSkip.
  - apply PAssign. apply aeval_p_value. apply Hw.
  - destruct Hw as [Hr Ha]. apply PPrim.
    + rewrite (defined_value r st Hr), H. reflexivity.
    + apply aeval_p_value. apply (Ha st H).
  - destruct Hw as [Hr _]. apply PPrimWrong. apply (true_not_false r st Hr H).
  - destruct Hw as [H1 H2]. apply (PSeq P st st1 o c1 c2 n1 n2); auto.
  - destruct Hw as [H1 _]. apply PSeqStop; auto.
  - destruct Hw as [Hb [H1 _]]. apply PIfTrue; auto. rewrite (defined_value b st Hb), H.
    reflexivity.
  - destruct Hw as [Hb [_ H2]]. apply PIfFalse; auto. rewrite (defined_value b st Hb), H.
    reflexivity.
  - destruct Hw as [Hb _]. apply PWhileEnd. rewrite (defined_value b st Hb), H. reflexivity.
  - pose proof Hw as Hw0. destruct Hw0 as [Hb [_ Hc]].
    apply (PWhileLoop P st st1 o b inv c n1 n2); auto.
    rewrite (defined_value b st Hb), H. reflexivity.
  - destruct Hw as [Hb [_ Hc]]. apply PWhileStop; auto.
    rewrite (defined_value b st Hb), H. reflexivity.
  - apply PProve. rewrite (defined_value b st Hw), H. reflexivity.
  - apply PProveWrong. apply (true_not_false b st Hw H).
  - apply PAssert. rewrite (defined_value b st Hw), H. reflexivity.
  - apply PAssertTrap. rewrite (defined_value b st Hw), H. reflexivity.
  - destruct (HP f) as [_ [Hpre _]]. apply PCallWrong. apply (true_not_false _ st Hpre H).
  - destruct (HP f) as [Hbody [Hpre Hpost]]. apply PCall.
    + rewrite (defined_value _ st Hpre), H. reflexivity.
    + apply IHexec. exact Hbody.
    + rewrite (defined_value _ st' Hpost), H1. reflexivity.
  - destruct (HP f) as [Hbody [Hpre Hpost]]. apply (PCallBroken P st st' f n).
    + rewrite (defined_value _ st Hpre), H. reflexivity.
    + apply IHexec. exact Hbody.
    + apply (true_not_false _ st' Hpost H1).
  - destruct (HP f) as [Hbody [Hpre _]]. apply PCallStop; auto.
    rewrite (defined_value _ st Hpre), H. reflexivity.
Qed.

(**md
**A program that keeps the rule has the same runs in both readings.**

Every run of the partial reading is a run of the total one, with the same outcome and the same
number of checks, and the other way round. So for such a program, reasoning in the total reading,
where `10 / 0` is `0`, says nothing false about what the program does: the states where the two
readings differ are never reached by an evaluation.

- [P:] the program, every body and contract of which keeps the rule.
- [c:] the statement run.
*)
Theorem defined_programs_agree (P : program) (c : stmt) :
  wd_program P -> wd c -> forall st o n, pexec P c st o n <-> exec P c st o n.
Proof.
  intros HP Hc st o n. split; intros H.
  - apply (pexec_exec P HP c st o n H Hc).
  - apply (exec_pexec P HP c st o n H Hc).
Qed.

(**md ## The elaborator in the partial reading

Elaboration keeps the rule. The statements it emits are the ones it was given, with some checks
removed and some inserted, and every check it inserts tests a requirement or a `require` that the
rule already asks to be defined. The emitted program's contracts are `true`.
*)

Lemma elab_wd (pv : prover) (pol : policy) (P : program) :
  wd_program P -> forall c G c' G', elab pv pol P G c = Some (c', G') -> wd c -> wd c'.
Proof.
  intros HP. induction c as [| x a | x r a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | b inv c0 IH
                           | b | b | f]; intros G c' G' He Hw;
    simpl in He; unfold guard in He; crush_elab; simpl in *; auto.
  - destruct Hw as [Hr Ha]. repeat split; auto.
  - destruct Hw as [H1 H2]. split; [apply (IH1 _ _ _ Heqo H1) | apply (IH2 _ _ _ Heqo0 H2)].
  - destruct Hw as [Hb [H1 H2]].
    repeat split; [exact Hb | apply (IH1 _ _ _ Heqo H1) | apply (IH2 _ _ _ Heqo0 H2)].
  - destruct Hw as [Hb [Hi Hc]]. repeat split; auto. apply (IH _ _ _ Heqo Hc).
  - destruct (HP f) as [_ [Hpre _]]. split; auto.
Qed.

(** The emitted program keeps the rule when its source does. *)
Lemma target_wd (pv : prover) (pol : policy) (P : program) (B : nat -> stmt) :
  wd_program P -> verified pv pol P B -> wd_program (target P B).
Proof.
  intros HP Hv f. destruct (verified_body pv pol P B f Hv) as [Gf [Ef _]].
  cbn [target body pre post]. split; [| split; intros st; discriminate].
  apply (elab_wd pv pol P HP _ _ _ _ Ef). apply HP.
Qed.

(**md
**The emitted program of a program that keeps the rule never goes wrong in the partial reading.**

This is `elaborated_program_never_goes_wrong` of [Elaboration](Clef.RFC0004.Elaboration.html), for
what the program means rather than for its total reading. No operation runs outside its
requirement, and no check, condition or value of the emitted program divides by zero. The prover
must be sound only in the total reading, which is the only one it reasons in. The facts are the
elaborator's, read as it reads them.

- [pv:] the prover, sound in the total reading.
- [P:] the source program, which keeps the rule.
- [B:] its elaborated bodies.
*)
Theorem defined_contracts_never_go_wrong (pv : prover) (pol : policy) (P : program)
  (B : nat -> stmt) :
  sound pv -> wd_program P -> verified pv pol P B ->
  forall c c' G G', wd c -> elab pv pol P G c = Some (c', G') ->
  forall st o n, holds st G -> pexec (target P B) c' st o n ->
  o <> Wrong /\ forall st', o = Done st' -> holds st' G'.
Proof.
  intros Hs HP Hv c c' G G' Hw He st o n HG H.
  apply (elaborated_program_never_goes_wrong pv pol P B Hs Hv c c' G G' He st o n HG).
  apply (pexec_exec (target P B) (target_wd pv pol P B HP Hv) c' st o n H).
  apply (elab_wd pv pol P HP c G c' G' He Hw).
Qed.

(**md
**The emitted program of a program that keeps the rule refines it in the partial reading.**

This is `elaboration_only_turns_wrong_into_trap`, in the partial reading on both sides. Every run of
the source ends the same way in the emitted program, except that where the source goes wrong, the
emitted program traps. That includes a source whose `require` is false at a call: under `Check` the
emitted call traps at its check.
*)
Theorem defined_contracts_refine (pv : prover) (pol : policy) (P : program) (B : nat -> stmt) :
  sound pv -> wd_program P -> verified pv pol P B ->
  forall c c' G G', wd c -> elab pv pol P G c = Some (c', G') ->
  forall st o n, holds st G -> pexec P c st o n ->
  exists n', pexec (target P B) c' st (trapped o) n'.
Proof.
  intros Hs HP Hv c c' G G' Hw He st o n HG H.
  destruct (elaboration_only_turns_wrong_into_trap pv pol P B Hs Hv c c' G G' He st o n HG
              (pexec_exec P HP c st o n H Hw)) as [n' Hn'].
  exists n'. apply (exec_pexec (target P B) (target_wd pv pol P B HP Hv) c' st _ n' Hn').
  apply (elab_wd pv pol P HP c G c' G' He Hw).
Qed.

(**md ## Without the rule

Each central theorem fails for a program that breaks the rule, in a program as small as one
statement.
*)

(** A program whose every function does nothing and promises nothing. *)
Definition idle : program := fun _ => Fdecl SSkip BTrue BTrue [].

Lemma idle_verified (pol : policy) : verified fold_prover pol idle (fun _ => SSkip).
Proof. destruct pol; intros f; vm_compute; reflexivity. Qed.

(** `10 / x < 1`, with `x` the variable `0`. *)
Definition ten_div_x_below_one : bexp := BLt (ADiv (ANum 10) (AVar 0%nat)) (ANum 1).

(**md
**The elaborator emits a check that divides by zero.**

Nothing settles `check (10 / x < 1)`, so the elaborator keeps the check. Where `x` is zero, the
total reading says the check passes, since `10 / 0` is `0`. In the partial reading the check
divides by zero. The check breaks the rule, since it has no value where `x` is zero.
*)
Theorem emitted_check_divides_by_zero :
  ~ defined ten_div_x_below_one /\
  elab fold_prover Check idle [] (SAssert ten_div_x_below_one) =
    Some (SAssert ten_div_x_below_one, [ten_div_x_below_one]) /\
  exec (target idle (fun _ => SSkip)) (SAssert ten_div_x_below_one) (fun _ => 0)
    (Done (fun _ => 0)) 1 /\
  pexec (target idle (fun _ => SSkip)) (SAssert ten_div_x_below_one) (fun _ => 0) Wrong 1.
Proof.
  split; [intros H; apply (H (fun _ => 0)); reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [apply XAssert; reflexivity | apply PAssertUndefined; reflexivity].
Qed.

(**md
**The claim that the emitted program never goes wrong in the partial reading, for every program, is
false.**

The check above is the counterexample. So `defined_contracts_never_go_wrong` needs the rule.
*)
Theorem never_wrong_without_the_rule_falsified :
  ~ (forall (pv : prover) (pol : policy) (P : program) (B : nat -> stmt),
       sound pv -> verified pv pol P B ->
       forall c c' G G', elab pv pol P G c = Some (c', G') ->
       forall st o n, holds st G -> pexec (target P B) c' st o n -> o <> Wrong).
Proof.
  intros H. destruct emitted_check_divides_by_zero as [_ [E [_ Hp]]].
  exact (H fold_prover Check idle (fun _ => SSkip) fold_prover_sound (idle_verified Check)
           _ _ _ _ E (fun _ => 0) Wrong 1%nat (holds_nil _) Hp eq_refl).
Qed.

(** `10 / 0 < 1`. *)
Definition ten_div_zero_below_one : bexp := BLt (ADiv (ANum 10) (ANum 0)) (ANum 1).

(**md
**Constant folding proves a contract that has no value.**

`prove (10 / 0 < 1)` is closed, and true in the total reading, so constant folding settles it and
the elaborator erases it. In the partial reading the obligation has no value, and the source goes
wrong at it on every run. The emitted program does nothing there and ends normally.
*)
Theorem folding_proves_an_undefined_contract :
  elab fold_prover Reject idle [] (SProve ten_div_zero_below_one) =
    Some (SSkip, [ten_div_zero_below_one]) /\
  (forall st, pexec idle (SProve ten_div_zero_below_one) st Wrong 0) /\
  (forall st o n, pexec (target idle (fun _ => SSkip)) SSkip st o n -> o = Done st).
Proof.
  split; [vm_compute; reflexivity |].
  split; [intros st; apply PProveWrong; discriminate |].
  intros st o n H. inversion H; reflexivity.
Qed.

(**md
**The claim that the emitted program refines the source in the partial reading, for every program,
is false.**

Where the source goes wrong at `prove (10 / 0 < 1)`, refinement asks the emitted program to trap.
It ends normally instead. So `defined_contracts_refine` needs the rule.
*)
Theorem refinement_without_the_rule_falsified :
  ~ (forall (pv : prover) (pol : policy) (P : program) (B : nat -> stmt),
       sound pv -> verified pv pol P B ->
       forall c c' G G', elab pv pol P G c = Some (c', G') ->
       forall st o n, holds st G -> pexec P c st o n ->
       exists n', pexec (target P B) c' st (trapped o) n').
Proof.
  intros H. destruct folding_proves_an_undefined_contract as [E [Hs Hskip]].
  destruct (H fold_prover Reject idle (fun _ => SSkip) fold_prover_sound (idle_verified Reject)
              _ _ _ _ E (fun _ => 0) Wrong 0%nat (holds_nil _) (Hs (fun _ => 0))) as [n' Hn'].
  discriminate (Hskip _ _ _ Hn').
Qed.

(**md ## Deciding the rule by syntax

The rule of [Purity](Clef.RFC0004.Purity.html), over the expressions of this RFC. A division is
allowed when its divisor is a nonzero numeral, or a variable that the left operand of an enclosing
`&&` shows to be nonzero, by `x <> 0` or `0 < x`. The value of a primitive operation may also use
what its requirement shows. Deciding it is one pass over each expression, with no solver, and its
storage is a list of variables.
*)

(** The variable a fact shows to be nonzero: `x <> 0` or `0 < x`. *)
Definition nonzero_of (b : bexp) : option var :=
  match b with
  | BNot (BEq (AVar x) (ANum 0)) => Some x
  | BLt (ANum 0) (AVar x) => Some x
  | _ => None
  end.

(** The variables a requirement shows to be nonzero when it holds. *)
Fixpoint shown_nonzero (b : bexp) : list var :=
  match b with
  | BAnd b c => shown_nonzero b ++ shown_nonzero c
  | b => match nonzero_of b with Some x => [x] | None => [] end
  end.

(** A divisor known to be nonzero.
    - [nz:] the variables known to be nonzero. *)
Definition divisor_safe (nz : list var) (a : aexp) : bool :=
  match a with
  | ANum n => negb (n =? 0)
  | AVar x => existsb (Nat.eqb x) nz
  | _ => false
  end.

(** Every division of an arithmetic expression has a safe divisor.
    - [nz:] the variables known to be nonzero. *)
Fixpoint aguarded (nz : list var) (a : aexp) : bool :=
  match a with
  | ANum _ | AVar _ => true
  | AAdd a b | ASub a b | AMul a b => aguarded nz a && aguarded nz b
  | ADiv a b => aguarded nz a && aguarded nz b && divisor_safe nz b
  end.

(** Every division of a Boolean expression has a safe divisor. The second operand of `&&` may use
    what the first shows.
    - [nz:] the variables known to be nonzero. *)
Fixpoint bguarded (nz : list var) (b : bexp) : bool :=
  match b with
  | BTrue | BFalse => true
  | BEq a c | BLe a c | BLt a c => aguarded nz a && aguarded nz c
  | BNot b => bguarded nz b
  | BAnd b c => bguarded nz b && bguarded (shown_nonzero b ++ nz) c
  | BOr b c => bguarded nz b && bguarded nz c
  end.

(** The rule, decided for a statement. *)
Fixpoint wd_check (c : stmt) : bool :=
  match c with
  | SSkip | SCall _ => true
  | SAssign _ a => aguarded [] a
  | SPrim _ r a => bguarded [] r && aguarded (shown_nonzero r) a
  | SSeq c1 c2 => wd_check c1 && wd_check c2
  | SIf b c1 c2 => bguarded [] b && wd_check c1 && wd_check c2
  | SWhile b inv c => bguarded [] b && bguarded [] inv && wd_check c
  | SProve b | SAssert b => bguarded [] b
  end.

(** The rule, decided for a function. *)
Definition wd_decl (d : fdecl) : bool :=
  wd_check (body d) && bguarded [] (pre d) && bguarded [] (post d).

Lemma nonzero_of_sound (b : bexp) (x : var) (st : state) :
  nonzero_of b = Some x -> beval st b = true -> st x <> 0.
Proof.
  intros H Hb. destruct b; simpl in H; try discriminate H;
    repeat (match type of H with
            | context [match ?e with _ => _ end] => destruct e; simpl in H; try discriminate H
            end);
    injection H as <-; simpl in Hb.
  - apply Z.ltb_lt in Hb. lia.
  - apply negb_true_iff in Hb. apply Z.eqb_neq in Hb. exact Hb.
Qed.

Lemma shown_nonzero_sound (st : state) (b : bexp) :
  beval st b = true -> forall x, In x (shown_nonzero b) -> st x <> 0.
Proof.
  induction b as [| | a c | a c | a c | b IHb | b IHb c IHc | b IHb c IHc]; intros Hb x Hx;
    cbn [shown_nonzero] in Hx.
  7: { simpl in Hb. apply andb_true_iff in Hb as [H1 H2].
       apply in_app_or in Hx as [Hx | Hx]; [apply (IHb H1) | apply (IHc H2)]; exact Hx. }
  all: match type of Hx with
       | In _ (match nonzero_of ?B with _ => _ end) =>
           destruct (nonzero_of B) as [y |] eqn:E; [| contradiction]
       end;
       destruct Hx as [<- | []]; exact (nonzero_of_sound _ _ _ E Hb).
Qed.

Lemma divisor_safe_sound (nz : list var) (a : aexp) (st : state) :
  divisor_safe nz a = true -> (forall x, In x nz -> st x <> 0) -> aeval st a <> 0.
Proof.
  intros H Hnz. destruct a as [n | x | | | |]; simpl in H; try discriminate H; simpl.
  - apply negb_true_iff in H. apply Z.eqb_neq. exact H.
  - apply existsb_exists in H as [y [Hy E]]. apply Nat.eqb_eq in E. subst. apply Hnz. exact Hy.
Qed.

(** An arithmetic expression the rule accepts has its total value. *)
Lemma aguarded_value (st : state) (nz : list var) (a : aexp) :
  aguarded nz a = true -> (forall x, In x nz -> st x <> 0) -> aeval_p st a = Some (aeval st a).
Proof.
  intros H Hnz.
  induction a as [n | x | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa b IHb];
    simpl in H |- *; auto.
  - apply andb_true_iff in H as [Ha Hb]. rewrite (IHa Ha), (IHb Hb). reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. rewrite (IHa Ha), (IHb Hb). reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. rewrite (IHa Ha), (IHb Hb). reflexivity.
  - apply andb_true_iff in H as [Hab Hd]. apply andb_true_iff in Hab as [Ha Hb].
    rewrite (IHa Ha), (IHb Hb).
    assert (E : (aeval st b =? 0) = false)
      by (apply Z.eqb_neq; apply (divisor_safe_sound nz b st Hd Hnz)).
    rewrite E. reflexivity.
Qed.

(** A Boolean expression the rule accepts has its total value. *)
Lemma bguarded_value (st : state) (b : bexp) :
  forall nz, bguarded nz b = true -> (forall x, In x nz -> st x <> 0) ->
  beval_p st b = Some (beval st b).
Proof.
  induction b as [| | a c | a c | a c | b IHb | b IHb c IHc | b IHb c IHc]; intros nz H Hnz;
    simpl in H |- *; auto.
  - apply andb_true_iff in H as [Ha Hc].
    rewrite (aguarded_value st nz a Ha Hnz), (aguarded_value st nz c Hc Hnz). reflexivity.
  - apply andb_true_iff in H as [Ha Hc].
    rewrite (aguarded_value st nz a Ha Hnz), (aguarded_value st nz c Hc Hnz). reflexivity.
  - apply andb_true_iff in H as [Ha Hc].
    rewrite (aguarded_value st nz a Ha Hnz), (aguarded_value st nz c Hc Hnz). reflexivity.
  - rewrite (IHb nz H Hnz). reflexivity.
  - apply andb_true_iff in H as [Hb Hc]. rewrite (IHb nz Hb Hnz).
    destruct (beval st b) eqn:E; [| reflexivity].
    apply (IHc (shown_nonzero b ++ nz) Hc).
    intros x Hx. apply in_app_or in Hx as [Hx | Hx]; [| apply Hnz; exact Hx].
    apply (shown_nonzero_sound st b E x Hx).
  - apply andb_true_iff in H as [Hb Hc]. rewrite (IHb nz Hb Hnz).
    destruct (beval st b); [reflexivity |]. apply (IHc nz Hc Hnz).
Qed.

Lemma bguarded_defined (b : bexp) : bguarded [] b = true -> defined b.
Proof.
  intros H st. rewrite (bguarded_value st b [] H (fun x Hx => match Hx with end)).
  discriminate.
Qed.

Lemma aguarded_defined (a : aexp) : aguarded [] a = true -> adefined a.
Proof.
  intros H st. rewrite (aguarded_value st [] a H (fun x Hx => match Hx with end)).
  discriminate.
Qed.

Lemma wd_check_sound (c : stmt) : wd_check c = true -> wd c.
Proof.
  induction c as [| x a | x r a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | b inv c0 IH | b | b | f];
    simpl; intros H; auto.
  - apply aguarded_defined. exact H.
  - apply andb_true_iff in H as [Hr Ha]. split; [apply bguarded_defined; exact Hr |].
    intros st Hrt. rewrite (aguarded_value st (shown_nonzero r) a Ha
                              (shown_nonzero_sound st r Hrt)).
    discriminate.
  - apply andb_true_iff in H as [H1 H2]. auto.
  - apply andb_true_iff in H as [Hb2 H2]. apply andb_true_iff in Hb2 as [Hb H1].
    repeat split; auto. apply bguarded_defined. exact Hb.
  - apply andb_true_iff in H as [Hbi Hc]. apply andb_true_iff in Hbi as [Hb Hi].
    repeat split; auto; apply bguarded_defined; assumption.
  - apply bguarded_defined. exact H.
  - apply bguarded_defined. exact H.
Qed.

(**md
**A program whose every function passes the syntactic rule keeps the rule.**

So `wd_program` is established by a pass over each function's syntax, linear in its size, with no
solver and no facts. It is decided once per function, where the function is written, and asks
nothing of the places it is called.
*)
Theorem checked_contracts_are_defined (P : program) :
  (forall f, wd_decl (P f) = true) -> wd_program P.
Proof.
  intros H f. specialize (H f). unfold wd_decl in H.
  apply andb_true_iff in H as [Hbp Hpost]. apply andb_true_iff in Hbp as [Hb Hpre].
  repeat split; [apply wd_check_sound | apply bguarded_defined | apply bguarded_defined];
    assumption.
Qed.

(** `0 <= x && 10 / (x + 1) > 2`, with `x` the variable `0`. *)
Definition shifted_divisor : bexp :=
  BAnd (BLe (ANum 0) (AVar 0%nat))
       (BLt (ANum 2) (ADiv (ANum 10) (AAdd (AVar 0%nat) (ANum 1)))).

(**md ## Deciding the rule by proof

The definedness condition of an expression is a Boolean expression that holds exactly where the
expression has a value. A division adds that its divisor is nonzero, and `&&` and `||` add the
condition of their right operand only where the left one does not decide them. It reads the
expression's own variables, so a prover can settle it like any other obligation.
*)

Fixpoint adef (a : aexp) : bexp :=
  match a with
  | ANum _ | AVar _ => BTrue
  | AAdd a b | ASub a b | AMul a b => BAnd (adef a) (adef b)
  | ADiv a b => BAnd (BAnd (adef a) (adef b)) (BNot (BEq b (ANum 0)))
  end.

Fixpoint bdef (b : bexp) : bexp :=
  match b with
  | BTrue | BFalse => BTrue
  | BEq a c | BLe a c | BLt a c => BAnd (adef a) (adef c)
  | BNot b => bdef b
  | BAnd b c => BAnd (bdef b) (BOr (BNot b) (bdef c))
  | BOr b c => BAnd (bdef b) (BOr b (bdef c))
  end.

Lemma adef_sound (st : state) (a : aexp) :
  beval st (adef a) = true -> aeval_p st a = Some (aeval st a).
Proof.
  induction a as [n | x | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa b IHb];
    simpl; intros H; auto.
  - apply andb_true_iff in H as [Ha Hb]. rewrite (IHa Ha), (IHb Hb). reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. rewrite (IHa Ha), (IHb Hb). reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. rewrite (IHa Ha), (IHb Hb). reflexivity.
  - apply andb_true_iff in H as [Hab Hd]. apply andb_true_iff in Hab as [Ha Hb].
    rewrite (IHa Ha), (IHb Hb). apply negb_true_iff in Hd. rewrite Hd. reflexivity.
Qed.

Lemma adef_complete (st : state) (a : aexp) :
  aeval_p st a <> None -> beval st (adef a) = true.
Proof.
  induction a as [n | x | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa b IHb];
    simpl; intros H; auto;
    (destruct (aeval_p st a) as [u |] eqn:Ea; [| exfalso; apply H; reflexivity]);
    (destruct (aeval_p st b) as [w |] eqn:Eb; [| exfalso; apply H; reflexivity]);
    rewrite IHa, IHb by discriminate; auto.
  destruct (w =? 0) eqn:Ew; [exfalso; apply H; reflexivity |].
  rewrite <- (aeval_p_agrees st b w Eb), Ew. reflexivity.
Qed.

Lemma bdef_sound (st : state) (b : bexp) :
  beval st (bdef b) = true -> beval_p st b = Some (beval st b).
Proof.
  induction b as [| | a c | a c | a c | b IHb | b IHb c IHc | b IHb c IHc];
    simpl; intros H; auto.
  - apply andb_true_iff in H as [Ha Hc]. rewrite (adef_sound st a Ha), (adef_sound st c Hc).
    reflexivity.
  - apply andb_true_iff in H as [Ha Hc]. rewrite (adef_sound st a Ha), (adef_sound st c Hc).
    reflexivity.
  - apply andb_true_iff in H as [Ha Hc]. rewrite (adef_sound st a Ha), (adef_sound st c Hc).
    reflexivity.
  - rewrite (IHb H). reflexivity.
  - apply andb_true_iff in H as [Hb Hc]. rewrite (IHb Hb).
    destruct (beval st b); simpl in Hc |- *; [apply IHc; exact Hc | reflexivity].
  - apply andb_true_iff in H as [Hb Hc]. rewrite (IHb Hb).
    destruct (beval st b); simpl in Hc |- *; [reflexivity | apply IHc; exact Hc].
Qed.

Lemma bdef_complete (st : state) (b : bexp) :
  beval_p st b <> None -> beval st (bdef b) = true.
Proof.
  induction b as [| | a c | a c | a c | b IHb | b IHb c IHc | b IHb c IHc];
    simpl; intros H; auto.
  1-3: destruct (aeval_p st a) as [u |] eqn:Ea; [| exfalso; apply H; reflexivity];
       destruct (aeval_p st c) as [w |] eqn:Ec; [| exfalso; apply H; reflexivity];
       rewrite (adef_complete st a), (adef_complete st c) by congruence; reflexivity.
  - apply IHb. destruct (beval_p st b); [discriminate | exfalso; apply H; reflexivity].
  - destruct (beval_p st b) as [[|] |] eqn:E; [| | exfalso; apply H; reflexivity];
      rewrite IHb by congruence; rewrite <- (beval_p_agrees st b _ E); simpl; auto.
  - destruct (beval_p st b) as [[|] |] eqn:E; [| | exfalso; apply H; reflexivity];
      rewrite IHb by congruence; rewrite <- (beval_p_agrees st b _ E); simpl; auto.
Qed.

(**md
**The definedness condition holds exactly where the expression has a value.**

So `bdef b` is not stronger than it needs to be: a contract is defined in every state if and only
if its definedness condition is true in every state.
*)
Theorem definedness_condition_is_exact (b : bexp) (st : state) :
  beval st (bdef b) = true <-> beval_p st b <> None.
Proof.
  split.
  - intros H. rewrite (bdef_sound st b H). discriminate.
  - apply bdef_complete.
Qed.

(**md
**A prover that settles the definedness condition with no facts settles the rule.**

Definedness is then an obligation like any other, and the cascade of
[Discharge](Clef.RFC0004.Discharge.html) applies to it: the syntactic rule first, since it is
cheapest, and a stronger stage for what it refuses. The obligation is raised once per contract,
with no facts, so its cost is paid where the contract is written and not at its uses.
*)
Theorem proved_definedness_is_definedness (pv : prover) (b : bexp) :
  sound pv -> pv [] (bdef b) = true -> defined b.
Proof.
  intros Hs H st. apply definedness_condition_is_exact.
  apply (Hs [] (bdef b) st H (holds_nil st)).
Qed.

(**md
**The syntactic rule refuses a contract that is defined in every state.**

`0 <= x && 10 / (x + 1) > 2` has a value in every state: where `x` is negative the left operand
decides it, and elsewhere `x + 1` is positive. The rule accepts only a numeral or a variable as a
divisor, so it refuses this one. Such a contract needs a prover for its definedness condition,
which costs compiler work the syntactic rule does not.
*)
Theorem syntactic_rule_is_incomplete :
  defined shifted_divisor /\ bguarded [] shifted_divisor = false.
Proof.
  split; [| reflexivity].
  intros st. apply definedness_condition_is_exact. simpl.
  destruct (0 <=? st 0%nat) eqn:E; simpl; [| reflexivity].
  apply negb_true_iff. apply Z.eqb_neq. apply Z.leb_le in E. lia.
Qed.

(**md ## A requirement that divides

The function at the head of this module. It requires `x <> 0 && 10 / x > 2` and computes `10 / x`
into `y`. The division in its body is a primitive operation that requires `x <> 0`, which the left
half of the `require` gives. It is called with `x` set to `3`.

The prover takes a fact apart at its `&&`s, so the conjunct `x <> 0` of the `require` settles the
body's division, and constant folding settles the call.
*)

(** The argument, and the variable that receives the result. *)
Definition xv : var := 0%nat.
Definition yv : var := 1%nat.

(** `x <> 0`. *)
Definition x_nonzero : bexp := BNot (BEq (AVar xv) (ANum 0)).

(** `10 / x`. *)
Definition ten_div_x : aexp := ADiv (ANum 10) (AVar xv).

(** `x <> 0 && 10 / x > 2`. *)
Definition scale_pre : bexp := BAnd x_nonzero (BLt (ANum 2) ten_div_x).

(** `y := 10 / x`, which requires `x <> 0`. *)
Definition scale_body : stmt := SPrim yv x_nonzero ten_div_x.

Definition scale : fdecl := Fdecl scale_body scale_pre BTrue [yv].

Definition scaling : program := fun _ => scale.

(** `x := k; scale ()`. *)
Definition call_scale (k : Z) : stmt := SSeq (SAssign xv (ANum k)) (SCall 0).

(** The facts a conjunction gives. *)
Fixpoint conjuncts (b : bexp) : list bexp :=
  match b with
  | BAnd b c => conjuncts b ++ conjuncts c
  | b => [b]
  end.

(** A prover that finds an obligation among the conjuncts of a fact, and folds constants. *)
Definition split_prover : prover :=
  fun G b => existsb (fun g => existsb (bexp_eqb b) (conjuncts g)) G || fold_prover G b.

Lemma conjuncts_hold (st : state) (b : bexp) :
  beval st b = true -> forall g, In g (conjuncts b) -> beval st g = true.
Proof.
  induction b as [| | a c | a c | a c | b IHb | b IHb c IHc | b IHb c IHc]; intros Hb g Hg;
    cbn [conjuncts] in Hg; try (destruct Hg as [<- | []]; exact Hb).
  simpl in Hb. apply andb_true_iff in Hb as [H1 H2].
  apply in_app_or in Hg as [Hg | Hg]; [apply (IHb H1) | apply (IHc H2)]; exact Hg.
Qed.

Lemma split_prover_sound : sound split_prover.
Proof.
  intros G b st H HG. unfold split_prover in H. apply orb_true_iff in H as [H | H].
  - apply existsb_exists in H as [g [Hg Hc]]. apply existsb_exists in Hc as [g' [Hg' E]].
    apply bexp_eqb_true in E. subst g'. apply (conjuncts_hold st g (HG g Hg) b Hg').
  - apply (fold_prover_sound G b st H HG).
Qed.

Lemma scaling_verified : verified split_prover Reject scaling (fun _ => scale_body).
Proof. intros f. vm_compute. reflexivity. Qed.

Lemma scaling_keeps_the_rule : wd_program scaling.
Proof. apply checked_contracts_are_defined. intros f. reflexivity. Qed.

(**md
**A requirement that divides costs no check, and the emitted program never divides by zero.**

The function passes the syntactic rule. Under `Reject`, the call `x := 3; scale ()` elaborates to
itself, and so does the body: nothing is checked and nothing is refused. Every run of the emitted
program in the partial reading executes no check and does not go wrong. So the hypotheses of
`defined_contracts_never_go_wrong` are met by a program whose `require` divides, and its
conclusion is not empty.
*)
Theorem dividing_requirement_costs_nothing :
  wd_decl scale = true /\
  elab split_prover Reject scaling [] (call_scale 3) =
    Some (call_scale 3, [BTrue; BEq (AVar xv) (ANum 3)]) /\
  forall st o n, pexec (target scaling (fun _ => scale_body)) (call_scale 3) st o n ->
    n = 0%nat /\ o <> Wrong.
Proof.
  assert (E : elab split_prover Reject scaling [] (call_scale 3) =
                Some (call_scale 3, [BTrue; BEq (AVar xv) (ANum 3)])) by (vm_compute; reflexivity).
  assert (Hc : wd (call_scale 3)) by (apply wd_check_sound; reflexivity).
  split; [reflexivity | split; [exact E |]].
  intros st o n H. split.
  - apply (no_checks_none_run (target scaling (fun _ => scale_body)) (call_scale 3) st o n);
      [intros f; reflexivity | reflexivity |].
    apply (pexec_exec _ (target_wd split_prover Reject scaling _ scaling_keeps_the_rule
                           scaling_verified) _ st o n H Hc).
  - apply (defined_contracts_never_go_wrong split_prover Reject scaling (fun _ => scale_body)
             split_prover_sound scaling_keeps_the_rule scaling_verified _ _ _ _ Hc E st o n
             (holds_nil st) H).
Qed.

(** `10 / x > 2`, with no guard. *)
Definition unguarded_pre : bexp := BLt (ANum 2) ten_div_x.

(**md
**The same requirement without its guard is refused, and has no value where `x` is zero.**

The syntactic rule refuses `require (10 / x > 2)`, and rightly: where `x` is zero it has no value.
So the rule accepts the guarded form and refuses the unguarded one, and it is neither empty nor
permissive.
*)
Theorem unguarded_requirement_refused :
  wd_decl (Fdecl scale_body unguarded_pre BTrue [yv]) = false /\ ~ defined unguarded_pre.
Proof.
  split; [reflexivity |]. intros H. apply (H (fun _ => 0)). reflexivity.
Qed.
