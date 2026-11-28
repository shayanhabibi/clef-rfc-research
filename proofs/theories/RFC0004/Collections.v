From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From Clef Require Import RFC0004.Language.
Open Scope Z_scope.

(**md # Collections

A contract about one value is one fact. A contract about every element of a collection can also
be one fact, if the language can state it: every element of `xs` satisfies `p`. This module
models what such a fact costs and saves, and weighs two decisions of the RFC: that a contract may
quantify over the elements of a collection, and that the contract of a higher-order library
function may be stated in terms of the contract of the function it is given.

```fsharp
let safeDivide (xs: int list) =
    xs
    |> List.filter (fun x -> x <> 0)   // ensure: every element is nonzero
    |> List.map (fun x -> 100 / x)     // each division requires its divisor nonzero
```

The library law of `filter` gives one quantified fact about its result. The contract of `map`
asks, for every element, the requirement of the function it applies. The second is discharged by
the first, once, whatever the length of the list, and no division is checked when the program
runs.

Collections are lists of integers. A function value carries its contract with it: `req` is the
requirement it places on its argument, and `run` is what it computes where the requirement holds.
*)

(**md ## Functions that carry a contract *)

(** A function value with its requirement. *)
Record fn : Type := Fn {
  req : Z -> bool;
  run : Z -> Z
}.

(** Mapping a function over a list, with no check. The result is [None], behaviour the language
    does not define, as soon as an element violates the function's requirement. *)
Fixpoint map_unchecked (F : fn) (xs : list Z) : option (list Z) :=
  match xs with
  | [] => Some []
  | x :: xs =>
      if req F x then
        match map_unchecked F xs with
        | Some ys => Some (run F x :: ys)
        | None => None
        end
      else None
  end.

(** Mapping a function over a list, testing its requirement before each element. The first
    element that fails the test traps, which is [None]. The number returned is the number of
    tests the run executed. *)
Fixpoint map_checked (F : fn) (xs : list Z) : option (list Z) * nat :=
  match xs with
  | [] => (Some [], 0%nat)
  | x :: xs =>
      if req F x then
        let (r, n) := map_checked F xs in (option_map (cons (run F x)) r, S n)
      else (None, 1%nat)
  end.

(**md ## The contract of `map`

The requirement of `map f xs` is that the requirement of `f` holds at every element of `xs`. It
names the contract of its argument and nothing else, so the body of `map` is verified once and
that one verification serves every function it is given.
*)

(** Where every element meets the requirement, the unchecked map is defined and is the map. *)
Lemma map_unchecked_all (F : fn) (xs : list Z) :
  forallb (req F) xs = true -> map_unchecked F xs = Some (map (run F) xs).
Proof.
  induction xs as [| x xs IH]; simpl; intros H; [reflexivity |].
  apply andb_true_iff in H as [Hx Hxs]. rewrite Hx, (IH Hxs). reflexivity.
Qed.

(** Where some element fails the requirement, the unchecked map is not defined. *)
Lemma map_unchecked_some_fails (F : fn) (xs : list Z) :
  forallb (req F) xs = false -> map_unchecked F xs = None.
Proof.
  induction xs as [| x xs IH]; simpl; intros H; [discriminate |].
  destruct (req F x); simpl in H; [rewrite (IH H); reflexivity | reflexivity].
Qed.

(** Where every element meets the requirement, the checked map tests every element. *)
Lemma map_checked_all (F : fn) (xs : list Z) :
  forallb (req F) xs = true -> map_checked F xs = (Some (map (run F) xs), length xs).
Proof.
  induction xs as [| x xs IH]; simpl; intros H; [reflexivity |].
  apply andb_true_iff in H as [Hx Hxs]. rewrite Hx, (IH Hxs). reflexivity.
Qed.

(** Where some element fails the requirement, the checked map traps. *)
Lemma map_checked_some_fails (F : fn) (xs : list Z) :
  forallb (req F) xs = false -> fst (map_checked F xs) = None.
Proof.
  induction xs as [| x xs IH]; simpl; intros H; [discriminate |].
  destruct (req F x); simpl in H; [| reflexivity].
  specialize (IH H). destruct (map_checked F xs) as [r n]. simpl in *. rewrite IH. reflexivity.
Qed.

(**md
**The contract of `map` is the contract of its argument at every element.**

For every function value, the unchecked map is defined exactly when the function's requirement
holds at every element, and its result is then the mapped list, of the same length. The
statement is the same for every function: the requirement is a parameter. A compiler verifies
the body of `map` once and stores one contract for it. At a call it instantiates the parameter
with the argument's requirement and does not verify the body of `map` again, so its work at the
call does not depend on the body of `map` or on the length of the list.

- [F:] the function mapped, with its contract.
*)
Theorem map_contract_is_parametric (F : fn) (xs : list Z) :
  (map_unchecked F xs <> None <-> forallb (req F) xs = true) /\
  (forall ys, map_unchecked F xs = Some ys -> ys = map (run F) xs /\ length ys = length xs).
Proof.
  split.
  - split.
    + intros H. destruct (forallb (req F) xs) eqn:E; [reflexivity |].
      exfalso. apply H. apply map_unchecked_some_fails. exact E.
    + intros H. rewrite (map_unchecked_all F xs H). discriminate.
  - intros ys H. destruct (forallb (req F) xs) eqn:E.
    + rewrite (map_unchecked_all F xs E) in H. injection H as <-.
      split; [reflexivity | apply length_map].
    + rewrite (map_unchecked_some_fails F xs E) in H. discriminate.
Qed.

(**md
**A check per element turns undefined behaviour into a trap, and changes nothing else.**

Where the unchecked map is defined, the checked map returns the same list and executes one test
per element. Where it is not defined, the checked map traps. The checks therefore buy a defined
failure, and cost one executed instruction per element on every run, including the runs that
never fail. This is the emitted-instructions ledger the rest of this module reduces.
*)
Theorem checked_map_agrees (F : fn) (xs : list Z) :
  (forall ys, map_unchecked F xs = Some ys -> map_checked F xs = (Some ys, length xs)) /\
  (map_unchecked F xs = None -> fst (map_checked F xs) = None).
Proof.
  split.
  - intros ys H. destruct (forallb (req F) xs) eqn:E.
    + rewrite (map_unchecked_all F xs E) in H. injection H as <-.
      apply map_checked_all. exact E.
    + rewrite (map_unchecked_some_fails F xs E) in H. discriminate.
  - intros H. destruct (forallb (req F) xs) eqn:E.
    + rewrite (map_unchecked_all F xs E) in H. discriminate.
    + apply map_checked_some_fails. exact E.
Qed.

(**md ## The law of `filter`

`filter` is a library function with a law: every element of its result satisfies the predicate
it was given. The law is proved once, with the library. A caller receives it as one fact about
the result, and pays nothing to establish it.
*)

(**md
**Every element of a filtered list satisfies the filter's predicate.**

The fact is stated by one `forallb`, so in its storage the compiler keeps one fact about the
result of `filter`, whatever its length. It is the law `filter` carries, and the proof is by
induction on the list, done once for every predicate, so it costs the compiler no work at a call.
*)
Theorem filter_establishes_forall (p : Z -> bool) (xs : list Z) :
  forallb p (filter p xs) = true.
Proof.
  induction xs as [| x xs IH]; simpl; [reflexivity |].
  destruct (p x) eqn:E; simpl; [rewrite E, IH; reflexivity | exact IH].
Qed.

(**md
**A map after a filter that establishes its requirement needs no check.**

When the filter's predicate implies the requirement of the function mapped, the unchecked map of
the filtered list is defined, and is the mapped list. The same pipeline with a check per element
executes one check for every element that passes the filter. The quantified fact therefore moves
the emitted-instructions ledger from the length of the filtered list to zero, and the
emitted-storage ledger loses the check and its trap path. The compiler pays for it with one
implication between two predicates, checked once at the call to `map`.

- [F:] the function mapped.
- [p:] the filter's predicate.
*)
Theorem map_after_filter_needs_no_checks (F : fn) (p : Z -> bool) (xs : list Z) :
  (forall x, p x = true -> req F x = true) ->
  map_unchecked F (filter p xs) = Some (map (run F) (filter p xs)) /\
  map_checked F (filter p xs) = (Some (map (run F) (filter p xs)), length (filter p xs)).
Proof.
  intros Hp.
  assert (H : forallb (req F) (filter p xs) = true).
  { apply forallb_forall. intros x Hx. apply Hp.
    apply (proj1 (forallb_forall p (filter p xs)) (filter_establishes_forall p xs) x Hx). }
  split; [apply map_unchecked_all | apply map_checked_all]; exact H.
Qed.

(**md ## Dividing by every element

Division requires a nonzero divisor. Squaring requires nothing.
*)

(** Whether an integer is not zero. *)
Definition nonzero (x : Z) : bool := negb (x =? 0).

(** Dividing a number by the argument. It requires the argument to be nonzero. *)
Definition divide (k : Z) : fn := Fn nonzero (fun x => k / x).

(** Squaring the argument. It requires nothing. *)
Definition square : fn := Fn (fun _ => true) (fun x => x * x).

(**md
**Dividing by every element is undefined over a zero, and defined once the zeros are filtered out.**

The function value `divide k` carries the requirement of division. Mapped over a list that holds
zero, it is not defined, and a compiler that cannot show the list holds no zero must either
reject the program or emit a check per element. Mapped over the list with its zeros filtered out,
it is defined on every list, and the requirement is discharged by the law of `filter` with no
check emitted.

- [k:] the number divided.
*)
Theorem divide_needs_filter (k : Z) (xs : list Z) :
  (In 0 xs -> map_unchecked (divide k) xs = None) /\
  map_unchecked (divide k) (filter nonzero xs) = Some (map (fun x => k / x) (filter nonzero xs)).
Proof.
  split.
  - intros H0. apply map_unchecked_some_fails.
    destruct (forallb (req (divide k)) xs) eqn:E; [| reflexivity].
    pose proof (proj1 (forallb_forall _ xs) E 0 H0) as H. discriminate H.
  - apply (map_after_filter_needs_no_checks (divide k) nonzero xs). auto.
Qed.

(** A function that requires nothing maps over every list with no check and no proof. *)
Lemma square_needs_nothing (xs : list Z) :
  map_unchecked square xs = Some (map (fun x => x * x) xs).
Proof.
  apply map_unchecked_all. induction xs as [| x xs IH]; simpl; [reflexivity | exact IH].
Qed.

(**md ## What the compiler stores

A compiler that can only state facts about single elements must keep one fact per element to
know something about all of them, and that is possible only when it knows the length. A compiler
that can state the quantified fact keeps one. This is the compiler-storage ledger.

An element fact says that the element at one position satisfies a predicate. A store of element
facts is the list of positions they are about.
*)

(** The element at a position, if there is one, satisfies a predicate. *)
Definition element_fact (p : Z -> bool) (xs : list Z) (i : nat) : Prop :=
  forall x, nth_error xs i = Some x -> p x = true.

(** A store of element facts establishes the quantified fact for lists of a given length: on every
    list of that length, for every predicate, when the stored facts hold the quantified fact
    does. *)
Definition establishes (ps : list nat) (len : nat) : Prop :=
  forall (p : Z -> bool) (xs : list Z),
    length xs = len -> (forall i, In i ps -> element_fact p xs i) -> forallb p xs = true.

Lemma nth_error_seq_value (len : nat) :
  forall (s j : nat) (y : nat), nth_error (seq s len) j = Some y -> y = (s + j)%nat.
Proof.
  induction len as [| len IH]; intros s j y H; simpl in H.
  - destruct j; discriminate.
  - destruct j as [| j]; simpl in H.
    + injection H as <-. lia.
    + apply IH in H. lia.
Qed.

(** One element fact per position establishes the quantified fact. *)
Lemma all_positions_establish (len : nat) : establishes (seq 0 len) len.
Proof.
  intros p xs Hlen HS. apply forallb_forall. intros x Hx.
  apply In_nth_error in Hx as [i Hi].
  assert (Hlt : (i < len)%nat).
  { rewrite <- Hlen. apply nth_error_Some. rewrite Hi. discriminate. }
  apply (HS i); [apply in_seq; lia | exact Hi].
Qed.

(** A store that establishes the quantified fact holds a fact about every position. *)
Lemma establishes_every_position (ps : list nat) (len : nat) :
  establishes ps len -> forall i, (i < len)%nat -> In i ps.
Proof.
  intros HS i Hi. destruct (in_dec Nat.eq_dec i ps) as [H | H]; [exact H | exfalso].
  set (xs := map Z.of_nat (seq 0 len)).
  set (p := fun x => negb (x =? Z.of_nat i)).
  assert (Hall : forallb p xs = true).
  { apply HS.
    - unfold xs. rewrite length_map. apply length_seq.
    - intros j Hj x Hx. unfold xs in Hx. rewrite nth_error_map in Hx.
      destruct (nth_error (seq 0 len) j) as [y |] eqn:E; [| discriminate].
      simpl in Hx. injection Hx as <-. apply nth_error_seq_value in E. simpl in E. subst y.
      unfold p. apply negb_true_iff. apply Z.eqb_neq. intros Ej.
      apply Nat2Z.inj in Ej. subst j. contradiction. }
  assert (Hin : In (Z.of_nat i) xs).
  { unfold xs. apply in_map. apply in_seq. lia. }
  pose proof (proj1 (forallb_forall p xs) Hall _ Hin) as Hp.
  unfold p in Hp. rewrite Z.eqb_refl in Hp. discriminate Hp.
Qed.

(**md
**Element facts cost one stored fact per element.**

Take a store of facts about single elements that establishes, for every list of a known length
and for a predicate the compiler knows nothing else about, that every element satisfies the
predicate. It holds at least as many facts as the list has elements, and one per position is
enough (`all_positions_establish`). The quantified fact `forallb p xs = true` is a single fact
for every length.
So a language without quantified contracts makes the compiler's storage grow with the data it
reasons about, where one with them keeps it constant.

- [ps:] the positions the stored element facts are about.
- [len:] the length of the lists.
*)
Theorem element_facts_grow_with_length (ps : list nat) (len : nat) :
  establishes ps len -> (len <= length ps)%nat.
Proof.
  intros HS. rewrite <- (length_seq len 0).
  apply NoDup_incl_length; [apply seq_NoDup |].
  intros i Hi. apply in_seq in Hi. apply (establishes_every_position ps len HS). lia.
Qed.

(**md
**The claim that element facts suffice for a list of unknown length is false.**

No finite store of element facts establishes the quantified fact for lists of every length. A
compiler without quantified contracts therefore cannot discharge the requirement of `map` on a
list whose length it does not know, and has to emit a check per element.
*)
Theorem element_facts_suffice_falsified :
  ~ exists ps : list nat, forall len, establishes ps len.
Proof.
  intros [ps HS]. pose proof (element_facts_grow_with_length ps (S (length ps)) (HS _)). lia.
Qed.
