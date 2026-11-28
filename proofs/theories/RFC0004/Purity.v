From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From Clef Require Import RFC0004.Language.
Open Scope Z_scope.

(**md # Purity

A contract that is erased must mean the same whether it is checked or not. This module models
what that asks of the expressions a contract may contain, and weighs the RFC's decision that
contract expressions are pure and defined:

- an expression with an effect, such as printing, cannot be erased, because the run with the
  check and the run without it differ in what they do;
- an expression with a partial operation, such as `10 / x`, is undefined in some state, so a
  requirement may use it only where the requirements before it make it defined.

```fsharp
let f (x: int) =
    require (x <> 0)
    require (10 / x > 2)   // defined, because the requirement before it holds
    ...
```

The model is a small language of contract expressions, separate from the expressions of
[Language](Clef.RFC0004.Language.html). Its division is undefined at zero, where the division of
`Language` is total, and it has `print`, which emits a value to the output of the run. Its integers
stand for truth values too: zero is false and every other value is true. Its fragment with neither
division nor output translates into the expressions of `Language` and means what the translation
means, which `core_contracts_are_language_expressions` shows.

This module states each rule in a language small enough to show why it is needed.
[Definedness](Clef.RFC0004.Definedness.html) carries the definedness rule to the programs of
[Language](Clef.RFC0004.Language.html), and proves the elaborator sound under it.
*)

(**md ## Contract expressions *)

Inductive cexp : Type :=
| CNum (n : Z)
| CVar (x : var)
| CAdd (a b : cexp)
| CDiv (a b : cexp)
| CEq (a b : cexp)
| CLt (a b : cexp)
| CNot (a : cexp)
| CAnd (a b : cexp)
| CPrint (a : cexp).

(** Combining the results of two operands, evaluated left to right. The output of the first comes
    before the output of the second. *)
Definition bin (f : Z -> Z -> option Z) (r1 r2 : option (Z * list Z)) : option (Z * list Z) :=
  match r1, r2 with
  | Some (u, t1), Some (v, t2) =>
      match f u v with
      | Some w => Some (w, t1 ++ t2)
      | None => None
      end
  | _, _ => None
  end.

(** The value of a contract expression and the output it emits, or [None] where it is undefined.
    Division by zero is undefined. `CAnd` evaluates its second operand only when the first is
    true. `CPrint` emits the value of its operand and returns it. *)
Fixpoint ceval (st : state) (e : cexp) : option (Z * list Z) :=
  match e with
  | CNum n => Some (n, [])
  | CVar x => Some (st x, [])
  | CAdd a b => bin (fun u v => Some (u + v)) (ceval st a) (ceval st b)
  | CDiv a b => bin (fun u v => if v =? 0 then None else Some (u / v)) (ceval st a) (ceval st b)
  | CEq a b => bin (fun u v => Some (if u =? v then 1 else 0)) (ceval st a) (ceval st b)
  | CLt a b => bin (fun u v => Some (if u <? v then 1 else 0)) (ceval st a) (ceval st b)
  | CNot a =>
      match ceval st a with
      | Some (u, t) => Some (if u =? 0 then 1 else 0, t)
      | None => None
      end
  | CAnd a b =>
      match ceval st a with
      | Some (u, t1) =>
          if u =? 0 then Some (0, t1)
          else
            match ceval st b with
            | Some (v, t2) => Some (if v =? 0 then 0 else 1, t1 ++ t2)
            | None => None
            end
      | None => None
      end
  | CPrint a =>
      match ceval st a with
      | Some (u, t) => Some (u, t ++ [u])
      | None => None
      end
  end.

(** A requirement holds in a state when it is defined there and its value is true. *)
Definition holds_c (st : state) (r : cexp) : Prop :=
  exists v t, ceval st r = Some (v, t) /\ v <> 0.

(**md ## Effects

A function with a checked requirement evaluates the requirement and then runs its body. With the
requirement erased, it runs only the body. The outcome of a run is the output it emits, or a
trap, or behaviour the language does not define.
*)

Inductive obs : Type :=
| Emits (t : list Z)
| Trapped
| Undefined.

(** A run of a body that emits [tb], after its requirement [r] is checked. *)
Definition run_checked (st : state) (r : cexp) (tb : list Z) : obs :=
  match ceval st r with
  | Some (v, t) => if v =? 0 then Trapped else Emits (t ++ tb)
  | None => Undefined
  end.

(** The same run with the requirement erased. *)
Definition run_erased (tb : list Z) : obs := Emits tb.

(** The requirement that prints `1` and holds. *)
Definition noisy : cexp := CPrint (CNum 1).

(**md
**The claim that a requirement that holds may be erased whatever it does is false.**

A requirement that prints, and holds, emits output when it is checked. Erasing it removes that
output, so the run with the check and the run without it are told apart by what they print. A
compiler cannot erase such a requirement. It must emit the check, in instructions and storage,
on every run, which is the cost the RFC's restriction to pure contracts avoids.
*)
Theorem effectful_requirement_erasure_falsified :
  ~ forall (st : state) (r : cexp) (tb : list Z),
      holds_c st r -> run_checked st r tb = run_erased tb.
Proof.
  intros H.
  assert (Hn : holds_c (fun _ => 0) noisy).
  { exists 1, [1]. split; [reflexivity | discriminate]. }
  pose proof (H (fun _ => 0) noisy [] Hn) as E. discriminate E.
Qed.

(** Whether an expression is free of output. *)
Fixpoint silent (e : cexp) : bool :=
  match e with
  | CNum _ | CVar _ => true
  | CAdd a b | CDiv a b | CEq a b | CLt a b | CAnd a b => silent a && silent b
  | CNot a => silent a
  | CPrint _ => false
  end.

Lemma bin_trace (f : Z -> Z -> option Z) (r1 r2 : option (Z * list Z)) (v : Z) (t : list Z) :
  bin f r1 r2 = Some (v, t) ->
  exists u1 t1 u2 t2, r1 = Some (u1, t1) /\ r2 = Some (u2, t2) /\ t = t1 ++ t2.
Proof.
  unfold bin. destruct r1 as [[u1 t1] |]; [| discriminate].
  destruct r2 as [[u2 t2] |]; [| discriminate].
  destruct (f u1 u2); [| discriminate]. intros H. injection H as _ <-.
  exists u1, t1, u2, t2. auto.
Qed.

(** An expression free of output emits none. *)
Lemma silent_emits_nothing (st : state) (e : cexp) :
  silent e = true -> forall v t, ceval st e = Some (v, t) -> t = [].
Proof.
  induction e as [n | x | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa
                 | a IHa b IHb | a IHa]; simpl; intros Hs v t H.
  - injection H as _ <-. reflexivity.
  - injection H as _ <-. reflexivity.
  - apply andb_true_iff in Hs as [Ha Hb].
    destruct (bin_trace _ _ _ v t H) as [u1 [t1 [u2 [t2 [E1 [E2 ->]]]]]].
    rewrite (IHa Ha _ _ E1), (IHb Hb _ _ E2). reflexivity.
  - apply andb_true_iff in Hs as [Ha Hb].
    destruct (bin_trace _ _ _ v t H) as [u1 [t1 [u2 [t2 [E1 [E2 ->]]]]]].
    rewrite (IHa Ha _ _ E1), (IHb Hb _ _ E2). reflexivity.
  - apply andb_true_iff in Hs as [Ha Hb].
    destruct (bin_trace _ _ _ v t H) as [u1 [t1 [u2 [t2 [E1 [E2 ->]]]]]].
    rewrite (IHa Ha _ _ E1), (IHb Hb _ _ E2). reflexivity.
  - apply andb_true_iff in Hs as [Ha Hb].
    destruct (bin_trace _ _ _ v t H) as [u1 [t1 [u2 [t2 [E1 [E2 ->]]]]]].
    rewrite (IHa Ha _ _ E1), (IHb Hb _ _ E2). reflexivity.
  - destruct (ceval st a) as [[u t1] |] eqn:E; [| discriminate].
    injection H as _ <-. apply (IHa Hs _ _ eq_refl).
  - apply andb_true_iff in Hs as [Ha Hb].
    destruct (ceval st a) as [[u t1] |] eqn:E; [| discriminate].
    rewrite (IHa Ha _ _ eq_refl) in H.
    destruct (u =? 0).
    + injection H as _ <-. reflexivity.
    + destruct (ceval st b) as [[w t2] |] eqn:E2; [| discriminate].
      injection H as _ <-. rewrite (IHb Hb _ _ eq_refl). reflexivity.
  - discriminate Hs.
Qed.

(**md
**A requirement free of output may be erased where it holds.**

Where a requirement that emits nothing holds, the run with the check and the run without it emit
the same output. Whether an expression emits nothing is decided by `silent`, a pass over its
syntax. So the compiler can tell, with work linear in the size of the contract, which checks it
may drop once their requirement is proved.
*)
Theorem silent_requirement_erasable (st : state) (r : cexp) (tb : list Z) :
  silent r = true -> holds_c st r -> run_checked st r tb = run_erased tb.
Proof.
  intros Hs [v [t [E Hv]]]. unfold run_checked, run_erased. rewrite E.
  rewrite (silent_emits_nothing st r Hs v t E).
  destruct (v =? 0) eqn:Ev; [apply Z.eqb_eq in Ev; contradiction | reflexivity].
Qed.

(**md ## Definedness

A requirement with a division is defined only where the divisor is not zero. The rule below lets
a requirement divide by a variable only when a requirement before it, or the left operand of an
`&&` around it, has shown that variable nonzero. It is a pass over the syntax and asks no solver.
[Definedness](Clef.RFC0004.Definedness.html) states the same rule over the expressions the
elaborator reads.
*)

(** The variables a requirement shows to be nonzero when it holds: `x <> 0`, and both sides of
    an `&&`. *)
Fixpoint learns (r : cexp) : list var :=
  match r with
  | CNot (CEq (CVar x) (CNum 0)) => [x]
  | CAnd a b => learns a ++ learns b
  | _ => []
  end.

(** A divisor is safe when it is a nonzero number, or a variable known to be nonzero.
    - [nz:] the variables known to be nonzero. *)
Definition safe_divisor (nz : list var) (b : cexp) : bool :=
  match b with
  | CNum n => negb (n =? 0)
  | CVar x => existsb (Nat.eqb x) nz
  | _ => false
  end.

(** Every division in an expression has a safe divisor. The second operand of `&&` may use what
    the first shows.
    - [nz:] the variables known to be nonzero. *)
Fixpoint guarded (nz : list var) (e : cexp) : bool :=
  match e with
  | CNum _ | CVar _ => true
  | CAdd a b | CEq a b | CLt a b => guarded nz a && guarded nz b
  | CDiv a b => guarded nz a && guarded nz b && safe_divisor nz b
  | CAnd a b => guarded nz a && guarded (learns a ++ nz) b
  | CNot a | CPrint a => guarded nz a
  end.

(** Every requirement of a list is guarded by those before it.
    - [nz:] the variables known to be nonzero before the list. *)
Fixpoint ordered (nz : list var) (rs : list cexp) : bool :=
  match rs with
  | [] => true
  | r :: rs => guarded nz r && ordered (learns r ++ nz) rs
  end.

(** Checking a list of requirements left to right. A requirement is evaluated only when every
    requirement before it holds. The result is whether all hold, or [None] where one that is
    evaluated is undefined. *)
Fixpoint check_all (st : state) (rs : list cexp) : option bool :=
  match rs with
  | [] => Some true
  | r :: rs =>
      match ceval st r with
      | Some (v, _) => if v =? 0 then Some false else check_all st rs
      | None => None
      end
  end.

Lemma bin_some (f : Z -> Z -> option Z) (u v w : Z) (t1 t2 : list Z) :
  f u v = Some w -> bin f (Some (u, t1)) (Some (v, t2)) = Some (w, t1 ++ t2).
Proof. intros H. unfold bin. rewrite H. reflexivity. Qed.

(** A requirement that holds shows what it learns. *)
Lemma learns_sound (st : state) (r : cexp) :
  forall v t, ceval st r = Some (v, t) -> v <> 0 -> forall x, In x (learns r) -> st x <> 0.
Proof.
  induction r as [n | y | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa
                 | a IHa b IHb | a IHa]; intros v t H Hv x Hx; simpl in Hx;
    try contradiction.
  - (* CNot *)
    destruct a as [| y | | | a1 a2 | | | |]; simpl in Hx; try contradiction.
    destruct a1 as [| y | | | | | | |]; simpl in Hx; try contradiction.
    destruct a2 as [m | | | | | | | |]; simpl in Hx; try contradiction.
    destruct m; simpl in Hx; try contradiction.
    destruct Hx as [<- | []]. simpl in H. unfold bin in H.
    destruct (st y =? 0) eqn:E; simpl in H; injection H as <- _.
    + exfalso. apply Hv. reflexivity.
    + apply Z.eqb_neq. exact E.
  - (* CAnd *)
    simpl in H. destruct (ceval st a) as [[u t1] |] eqn:Ea; [| discriminate].
    destruct (u =? 0) eqn:Eu.
    + injection H as <- _. exfalso. apply Hv. reflexivity.
    + destruct (ceval st b) as [[w t2] |] eqn:Eb; [| discriminate].
      injection H as <- _.
      destruct (w =? 0) eqn:Ew; [exfalso; apply Hv; reflexivity |].
      apply in_app_or in Hx as [Hx | Hx].
      * apply (IHa u t1 eq_refl); [apply Z.eqb_neq; exact Eu | exact Hx].
      * apply (IHb w t2 eq_refl); [apply Z.eqb_neq; exact Ew | exact Hx].
Qed.

(** A guarded expression is defined in every state where the variables it relies on are
    nonzero. *)
Lemma guarded_defined (st : state) (e : cexp) :
  forall nz, guarded nz e = true -> (forall x, In x nz -> st x <> 0) ->
  exists v t, ceval st e = Some (v, t).
Proof.
  induction e as [n | y | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa
                 | a IHa b IHb | a IHa]; intros nz Hg Hnz; simpl in Hg |- *.
  - eauto.
  - eauto.
  - apply andb_true_iff in Hg as [Ha Hb].
    destruct (IHa nz Ha Hnz) as [u [t1 E1]]. destruct (IHb nz Hb Hnz) as [w [t2 E2]].
    rewrite E1, E2. eexists. eexists. apply bin_some. reflexivity.
  - apply andb_true_iff in Hg as [Hab Hd]. apply andb_true_iff in Hab as [Ha Hb].
    destruct (IHa nz Ha Hnz) as [u [t1 E1]]. destruct (IHb nz Hb Hnz) as [w [t2 E2]].
    rewrite E1, E2.
    assert (Hw : w <> 0).
    { destruct b as [m | x | | | | | | |]; simpl in Hd; try discriminate Hd.
      - simpl in E2. injection E2 as <- _. apply negb_true_iff in Hd.
        apply Z.eqb_neq. exact Hd.
      - simpl in E2. injection E2 as <- _. apply existsb_exists in Hd as [z [Hz Ez]].
        apply Nat.eqb_eq in Ez. subst z. apply Hnz. exact Hz. }
    eexists. eexists. apply bin_some. apply Z.eqb_neq in Hw. rewrite Hw. reflexivity.
  - apply andb_true_iff in Hg as [Ha Hb].
    destruct (IHa nz Ha Hnz) as [u [t1 E1]]. destruct (IHb nz Hb Hnz) as [w [t2 E2]].
    rewrite E1, E2. eexists. eexists. apply bin_some. reflexivity.
  - apply andb_true_iff in Hg as [Ha Hb].
    destruct (IHa nz Ha Hnz) as [u [t1 E1]]. destruct (IHb nz Hb Hnz) as [w [t2 E2]].
    rewrite E1, E2. eexists. eexists. apply bin_some. reflexivity.
  - destruct (IHa nz Hg Hnz) as [u [t1 E1]]. rewrite E1. eauto.
  - apply andb_true_iff in Hg as [Ha Hb].
    destruct (IHa nz Ha Hnz) as [u [t1 E1]]. rewrite E1.
    destruct (u =? 0) eqn:Eu; [eauto |].
    assert (Hnz' : forall x, In x (learns a ++ nz) -> st x <> 0).
    { intros x Hx. apply in_app_or in Hx as [Hx | Hx]; [| apply Hnz; exact Hx].
      apply (learns_sound st a u t1 E1); [apply Z.eqb_neq; exact Eu | exact Hx]. }
    destruct (IHb _ Hb Hnz') as [w [t2 E2]]. rewrite E2. eauto.
  - destruct (IHa nz Hg Hnz) as [u [t1 E1]]. rewrite E1. eauto.
Qed.

(**md
**Requirements in order, each guarded by those before it, are defined in every state.**

If `ordered` accepts a list of requirements, checking them left to right never meets an undefined
operation, in any state. The compiler's work is one pass over the requirements, and its storage
is the list of variables known nonzero. No check is emitted for the divisions: the requirements
before them are what make them defined, and those requirements are themselves checked or proved.

- [rs:] the requirements, in the order they are written.
*)
Theorem ordered_requirements_defined (rs : list cexp) :
  ordered [] rs = true -> forall st, check_all st rs <> None.
Proof.
  intros H st.
  assert (G : forall qs nz, ordered nz qs = true -> (forall x, In x nz -> st x <> 0) ->
                check_all st qs <> None).
  { induction qs as [| r qs IH]; intros nz Ho Hnz; simpl; [discriminate |].
    simpl in Ho. apply andb_true_iff in Ho as [Hg Ho].
    destruct (guarded_defined st r nz Hg Hnz) as [v [t E]]. rewrite E.
    destruct (v =? 0) eqn:Ev; [discriminate |].
    apply (IH (learns r ++ nz) Ho).
    intros x Hx. apply in_app_or in Hx as [Hx | Hx]; [| apply Hnz; exact Hx].
    apply (learns_sound st r v t E); [apply Z.eqb_neq; exact Ev | exact Hx]. }
  apply (G rs [] H). intros x [].
Qed.

(**md ## Dividing in a requirement *)

(** `x <> 0`, with `x` the variable `0`. *)
Definition x_nonzero : cexp := CNot (CEq (CVar 0%nat) (CNum 0)).

(** `10 / x > 2`. *)
Definition ten_div_x : cexp := CLt (CNum 2) (CDiv (CNum 10) (CVar 0%nat)).

(**md
**The claim that `10 / x > 2` is defined in every state is false.**

Where `x` is zero the requirement divides by zero, and its meaning is not defined. A contract
language that admitted it without a guard would make the meaning of the contract, and of every
proof that uses it, depend on behaviour the language does not define. Without a guard the
compiler must reject the requirement, or emit a test of the divisor before it, which costs an
instruction on every run.
*)
Theorem undefined_requirement_falsified : ~ forall st, ceval st ten_div_x <> None.
Proof.
  intros H. apply (H (fun _ => 0)). reflexivity.
Qed.

(**md
**`10 / x > 2` is defined under `x <> 0`, and only in that order.**

In every state where `x` is nonzero, `10 / x > 2` evaluates. The rule `ordered` accepts the
requirements `x <> 0` then `10 / x > 2`, and checking them in that order is defined in every
state. It rejects the reverse order, and checking that order is undefined where `x` is zero.
Requirements are therefore read left to right, each defined under the ones before it, as in the
example at the head of this module.
*)
Theorem guarded_requirement_defined :
  (forall st, st 0%nat <> 0 -> ceval st ten_div_x <> None) /\
  ordered [] [x_nonzero; ten_div_x] = true /\
  (forall st, check_all st [x_nonzero; ten_div_x] <> None) /\
  ordered [] [ten_div_x; x_nonzero] = false /\
  check_all (fun _ => 0) [ten_div_x; x_nonzero] = None.
Proof.
  split; [| split; [reflexivity | split; [| split; reflexivity]]].
  - intros st H.
    destruct (guarded_defined st ten_div_x [0%nat] eq_refl) as [v [t E]].
    + intros x [<- | []]. exact H.
    + rewrite E. discriminate.
  - apply ordered_requirements_defined. reflexivity.
Qed.

(**md ## The restricted language

Without division and without output, a contract expression is an expression of
[Language](Clef.RFC0004.Language.html). Its evaluation is defined in every state and emits
nothing, and an obligation built from it, `SProve b`, never changes the state and executes no
check. That is the restriction that makes erasure sound by construction.
*)

(** An arithmetic contract expression as an expression of the language, where it is one. *)
Fixpoint to_aexp (e : cexp) : option aexp :=
  match e with
  | CNum n => Some (ANum n)
  | CVar x => Some (AVar x)
  | CAdd a b =>
      match to_aexp a, to_aexp b with
      | Some a', Some b' => Some (AAdd a' b')
      | _, _ => None
      end
  | _ => None
  end.

(** A Boolean contract expression as an expression of the language, where it is one. *)
Fixpoint to_bexp (e : cexp) : option bexp :=
  match e with
  | CEq a b =>
      match to_aexp a, to_aexp b with
      | Some a', Some b' => Some (BEq a' b')
      | _, _ => None
      end
  | CLt a b =>
      match to_aexp a, to_aexp b with
      | Some a', Some b' => Some (BLt a' b')
      | _, _ => None
      end
  | CNot a => option_map BNot (to_bexp a)
  | CAnd a b =>
      match to_bexp a, to_bexp b with
      | Some a', Some b' => Some (BAnd a' b')
      | _, _ => None
      end
  | _ => None
  end.

Lemma to_aexp_agrees (st : state) (e : cexp) :
  forall a, to_aexp e = Some a -> ceval st e = Some (aeval st a, []).
Proof.
  induction e as [n | x | a IHa b IHb | | | | | |]; intros c H; simpl in H; try discriminate H.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - destruct (to_aexp a) as [a' |]; [| discriminate].
    destruct (to_aexp b) as [b' |]; [| discriminate].
    injection H as <-. simpl. rewrite (IHa a' eq_refl), (IHb b' eq_refl). reflexivity.
Qed.

(**md
**A contract expression without division or output means what its translation means.**

Where a contract expression translates to a Boolean expression of
[Language](Clef.RFC0004.Language.html), it is defined in every state, emits nothing, and is true
exactly where the translation is. So the restricted contract language is reasoned about with the
`bexp` of the other modules of this RFC, and a compiler reasoning about it carries no definedness
or effect side condition in its work or its storage.

- [e:] the contract expression.
*)
Theorem core_contracts_are_language_expressions (e : cexp) :
  forall b, to_bexp e = Some b ->
  forall st, ceval st e = Some (if beval st b then 1 else 0, []).
Proof.
  induction e as [| | | | a _ b _ | a _ b _ | a IHa | a IHa b IHb |]; intros c H st;
    simpl in H; try discriminate H.
  - destruct (to_aexp a) as [a' |] eqn:Ea; [| discriminate].
    destruct (to_aexp b) as [b' |] eqn:Eb; [| discriminate].
    injection H as <-. simpl.
    rewrite (to_aexp_agrees st a a' Ea), (to_aexp_agrees st b b' Eb). reflexivity.
  - destruct (to_aexp a) as [a' |] eqn:Ea; [| discriminate].
    destruct (to_aexp b) as [b' |] eqn:Eb; [| discriminate].
    injection H as <-. simpl.
    rewrite (to_aexp_agrees st a a' Ea), (to_aexp_agrees st b b' Eb). reflexivity.
  - destruct (to_bexp a) as [a' |]; [| discriminate].
    injection H as <-. simpl. rewrite (IHa a' eq_refl st).
    destruct (beval st a'); reflexivity.
  - destruct (to_bexp a) as [a' |]; [| discriminate].
    destruct (to_bexp b) as [b' |]; [| discriminate].
    injection H as <-. simpl. rewrite (IHa a' eq_refl st).
    destruct (beval st a'); simpl; [| reflexivity].
    rewrite (IHb b' eq_refl st). destruct (beval st b'); reflexivity.
Qed.

(**md
**A proof obligation over a pure, total expression has no run-time form.**

Every run of `SProve b` executes no check and either leaves the state as it was or goes wrong.
Where `b` holds, its runs are exactly the runs of `SSkip`. So once the compiler has discharged
the obligation, erasing it changes no run: it costs nothing in emitted instructions or emitted
storage. No side condition about effects is needed, because `bexp` has none, and none about
definedness, because this theorem is about the total reading.
[Definedness](Clef.RFC0004.Definedness.html) says what the partial reading adds.

- [b:] the obligation.
*)
Theorem pure_total_requirements_erasable (P : program) (b : bexp) (st : state) :
  (forall o n, exec P (SProve b) st o n -> n = 0%nat /\ (o = Done st \/ o = Wrong)) /\
  (beval st b = true -> forall o n, exec P (SProve b) st o n <-> exec P SSkip st o n).
Proof.
  split.
  - intros o n H. inversion H; subst; auto.
  - intros Hb o n. split; intros H; inversion H; subst.
    + apply XSkip.
    + congruence.
    + apply XProve. exact Hb.
Qed.

(**md ## Requirements that are not propositions

A requirement that reads a source of randomness has a value that depends on more than the state.
It is not a fact about the state, so no contract states it, and it cannot be proved once and
erased.
*)

(**md
**The claim that a requirement reading a random source is a contract is false.**

No Boolean expression of the language has, in every state, the value of a test on a random
source: two sources that differ give two answers in the same state. Such a requirement can only
be checked when the program runs, each time it runs.
*)
Theorem random_requirement_falsified :
  ~ exists b : bexp, forall (rnd : nat -> Z) (st : state), beval st b = (rnd 0%nat =? 0).
Proof.
  intros [b H].
  pose proof (H (fun _ => 0) (fun _ => 0)) as H0.
  pose proof (H (fun _ => 1) (fun _ => 0)) as H1.
  simpl in H0, H1. congruence.
Qed.
