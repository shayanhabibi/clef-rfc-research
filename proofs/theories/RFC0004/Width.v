From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From Clef Require Import RFC0004.Language RFC0004.Elaboration.
Open Scope Z_scope.

(**md # Width

Clef has no integer type named by its width. The width of a value is derived from its analysed
range ([Width Inference §3](https://clef-lang.com/spec/draft/width-inference/#3-width-derivation-integers)),
arithmetic on analysed ranges does not overflow, and defined machine wrapping does not stand in for
exact source arithmetic
([§10](https://clef-lang.com/spec/draft/width-inference/#10-normative-requirements), items 7 and
12). A fixed width enters a program in two places only.

- **A boundary** whose representation a declaration fixes, such as a C ABI parameter, a register
  or a wire field. The obligation there is that the value's range is covered (§7, `CCS8012`).
- **A realization**, the representation the compiler selects for each value it computes. It must
  cover every intermediate, not only the result (§7.1).

So the integers of a contract are exact, as in the platform-predicate fragment, and width is a
question of realization. An erased contract is never realized, so its exact arithmetic costs
nothing. A check runs, so its arithmetic needs registers, and this module prices them in bits.

```fsharp
let double x =
    require (0 <= x && x <= 100)   // a range fact: x + x is in [0, 200]
    out <- x + x                   // out is a byte: coverage is settled by the range, no check
```

The module has five parts.

- **Widths from ranges.** `bits` is the width formula of §3. It covers its range
  (`width_covers_range`), and no narrower width of the same signedness does (`width_is_least`).
- **Realizing a check.** `arange` is interval analysis (`range_analysis_is_sound`). `beval_at`
  computes a check in one representation, wrapping as two's-complement hardware does. In the
  *capacity* of the check, the representation that holds every intermediate, the realization is
  exact (`check_at_capacity_is_exact`), and no narrower representation holds them all
  (`capacity_is_least`). In its operands' width it is not exact: the check that two bytes sum to a
  byte needs nine bits, and computed in a byte it never fails (`byte_check_in_a_byte_never_fails`).
- **A boundary is a requirement.** A write to a declared representation is a primitive operation
  whose requirement is coverage, stated in exact arithmetic, so the elaborator of
  [Elaboration](Clef.RFC0004.Elaboration.html) needs no new rule for it. `range_prover` settles
  coverage by interval analysis over the range facts the elaborator holds, with no solver
  (`range_prover_sound`). A `require` that bounds a parameter is such a fact.
- **A worked example.** `double` above writes `x + x` to a byte with no check
  (`bounded_requirement_sizes_the_boundary`). Without its `require` the write is refused, since the
  range is unknown and §6 forbids guessing a width (`unbounded_boundary_write_refused`). With a
  looser `require`, the check that `Check` emits needs eleven bits for a value stored in eight
  (`checked_boundary_needs_eleven_bits`).
- **Wrapping contracts are refuted.** `x < x + 1` holds for every integer and is false at the top
  of every representation (`wrapping_contract_is_false`). A contract read in its operands' width
  would mean something other than what it says, and its proofs would be about bit-vectors.

| Contract | Emitted storage | Compiler work |
|---|---|---|
| Erased: `require`, `ensure`, `prove`, `invariant` | None: never realized | Its obligations, in exact arithmetic |
| A `check`, or an unsettled obligation under `Check` | One test, computed in its capacity: the bits of the hull of its intermediates | One pass over the check to find its capacity, with no solver |
| A boundary write | None when its range is covered | The coverage obligation, settled by interval analysis when the facts bound the value |
*)

(**md ## Widths from ranges *)

(** A range of integers, `[lo, hi]`. *)
Definition range : Type := (Z * Z)%type.

(** A value lies in a range. *)
Definition within (r : range) (v : Z) : Prop := fst r <= v <= snd r.

(** One range lies inside another. *)
Definition inside (r t : range) : Prop := fst t <= fst r /\ snd r <= snd t.

(** Whether one range lies inside another. *)
Definition insideb (r t : range) : bool := (fst t <=? fst r) && (snd r <=? snd t).

Lemma insideb_inside (r t : range) : insideb r t = true -> inside r t.
Proof.
  unfold insideb, inside. intros H. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1, H2. lia.
Qed.

Lemma inside_insideb (r t : range) : inside r t -> insideb r t = true.
Proof.
  unfold insideb, inside. intros H. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma within_inside (r t : range) (v : Z) : within r v -> inside r t -> within t v.
Proof. unfold within, inside. lia. Qed.

Lemma inside_trans (r s t : range) : inside r s -> inside s t -> inside r t.
Proof. unfold inside. lia. Qed.

(** The width of §3: `ceil(log2(hi + 1))` bits unsigned when the range is nonnegative, and
    `1 + ceil(log2(max(|lo|, hi + 1)))` bits signed otherwise. A nonnegative range spends no sign
    bit. *)
Definition bits (r : range) : Z :=
  if fst r <? 0 then 1 + Z.log2_up (Z.max (- fst r) (snd r + 1)) else Z.log2_up (snd r + 1).

(** A representation: its signedness and its width. *)
Record rep : Type := Rep { signed : bool; width : Z }.

(** The values a representation holds. *)
Definition held (k : rep) : range :=
  if signed k then (- 2 ^ (width k - 1), 2 ^ (width k - 1) - 1) else (0, 2 ^ width k - 1).

(** The representation width inference selects for a range. *)
Definition rep_of (r : range) : rep := Rep (fst r <? 0) (bits r).

Lemma pow_log2_up (a : Z) : a <= 2 ^ Z.log2_up a.
Proof.
  destruct (Z.le_gt_cases a 0) as [H | H].
  - rewrite Z.log2_up_nonpos by lia. simpl. lia.
  - apply (proj2 (Z.log2_log2_up_spec a H)).
Qed.

(**md
**The width of §3 holds every value of its range.**
*)
Theorem width_covers_range (r : range) : inside r (held (rep_of r)).
Proof.
  destruct r as [lo hi]. unfold inside, held, rep_of, bits. cbn [fst snd signed width].
  destruct (lo <? 0) eqn:E.
  - apply Z.ltb_lt in E.
    replace (1 + Z.log2_up (Z.max (- lo) (hi + 1)) - 1)
      with (Z.log2_up (Z.max (- lo) (hi + 1))) by lia.
    pose proof (pow_log2_up (Z.max (- lo) (hi + 1))). cbn [fst snd]. lia.
  - apply Z.ltb_ge in E. pose proof (pow_log2_up (hi + 1)). cbn [fst snd]. lia.
Qed.

(**md
**No narrower width of the same signedness holds a nonempty range.**

So the width of §3 is exactly the storage a value of that range needs, and an analysis that
narrows a range saves exactly the bits the formula drops.

- [r:] the range, which must be nonempty.
- [w:] a width that holds it.
*)
Theorem width_is_least (r : range) (w : Z) :
  fst r <= snd r -> 0 <= w -> inside r (held (Rep (fst r <? 0) w)) -> bits r <= w.
Proof.
  destruct r as [lo hi]. unfold inside, held, bits. cbn [fst snd signed width]. intros Hr Hw.
  destruct (lo <? 0) eqn:E; cbn [fst snd]; intros [H1 H2].
  - apply Z.ltb_lt in E. destruct (Z.lt_ge_cases (w - 1) 0).
    + rewrite Z.pow_neg_r in H1 by lia. lia.
    + enough (Z.log2_up (Z.max (- lo) (hi + 1)) <= w - 1) by lia.
      apply Z.log2_up_le_pow2; lia.
  - apply Z.ltb_ge in E. apply Z.log2_up_le_pow2; lia.
Qed.

(**md ## Ranges of expressions

Interval analysis, as §2 states it: a literal is a point, and arithmetic propagates intervals. A
product takes the extremes of the four corner products. A quotient is no larger in magnitude than
its dividend, whatever the divisor, since the total division of
[Language](Clef.RFC0004.Language.html) gives `0` for a zero divisor.
*)

(** The ranges known for variables. A variable with no range has none. *)
Definition renv : Type := var -> option range.

(** A state keeps every known range. *)
Definition in_env (R : renv) (st : state) : Prop := forall x r, R x = Some r -> within r (st x).

Definition add_range (r s : range) : range := (fst r + fst s, snd r + snd s).
Definition sub_range (r s : range) : range := (fst r - snd s, snd r - fst s).
Definition mul_range (r s : range) : range :=
  (Z.min (Z.min (fst r * fst s) (fst r * snd s)) (Z.min (snd r * fst s) (snd r * snd s)),
   Z.max (Z.max (fst r * fst s) (fst r * snd s)) (Z.max (snd r * fst s) (snd r * snd s))).
Definition div_range (r s : range) : range :=
  (- Z.max (Z.abs (fst r)) (Z.abs (snd r)), Z.max (Z.abs (fst r)) (Z.abs (snd r))).

(** Combining two ranges, where both exist. *)
Definition lift_range (f : range -> range -> range) (u v : option range) : option range :=
  match u, v with
  | Some r, Some s => Some (f r s)
  | _, _ => None
  end.

(** The range of an arithmetic expression, where every variable it reads has one. *)
Fixpoint arange (R : renv) (a : aexp) : option range :=
  match a with
  | ANum n => Some (n, n)
  | AVar x => R x
  | AAdd a b => lift_range add_range (arange R a) (arange R b)
  | ASub a b => lift_range sub_range (arange R a) (arange R b)
  | AMul a b => lift_range mul_range (arange R a) (arange R b)
  | ADiv a b => lift_range div_range (arange R a) (arange R b)
  end.

Lemma lift_range_some (f : range -> range -> range) (u v : option range) (t : range) :
  lift_range f u v = Some t -> exists r s, u = Some r /\ v = Some s /\ t = f r s.
Proof.
  unfold lift_range. destruct u as [r |]; [| discriminate]. destruct v as [s |]; [| discriminate].
  intros H. injection H as <-. eauto.
Qed.

Lemma mul_between (l1 h1 l2 h2 x y : Z) :
  l1 <= x <= h1 -> l2 <= y <= h2 ->
  Z.min (Z.min (l1 * l2) (l1 * h2)) (Z.min (h1 * l2) (h1 * h2)) <= x * y <=
  Z.max (Z.max (l1 * l2) (l1 * h2)) (Z.max (h1 * l2) (h1 * h2)).
Proof.
  intros Hx Hy.
  assert (A : Z.min (l1 * y) (h1 * y) <= x * y <= Z.max (l1 * y) (h1 * y)).
  { destruct (Z.le_ge_cases 0 y); split; nia. }
  assert (B1 : Z.min (l1 * l2) (l1 * h2) <= l1 * y <= Z.max (l1 * l2) (l1 * h2)).
  { destruct (Z.le_ge_cases 0 l1); split; nia. }
  assert (B2 : Z.min (h1 * l2) (h1 * h2) <= h1 * y <= Z.max (h1 * l2) (h1 * h2)).
  { destruct (Z.le_ge_cases 0 h1); split; nia. }
  lia.
Qed.

Lemma div_abs_le (a b : Z) : Z.abs (a / b) <= Z.abs a.
Proof.
  destruct (Z.eq_dec b 0) as [-> | Hb]; [rewrite Z.div_0_r; lia |].
  pose proof (Z.div_mod a b Hb) as E.
  destruct (Z.lt_trichotomy b 0) as [Hn | [Hz | Hp]]; [| contradiction |].
  - pose proof (Z.mod_neg_bound a b Hn). nia.
  - pose proof (Z.mod_pos_bound a b Hp). nia.
Qed.

(**md
**Interval analysis is sound.**

In every state that keeps the known ranges, an expression's value lies in the range the analysis
gives it.

- [R:] the known ranges.
- [st:] a state that keeps them.
*)
Theorem range_analysis_is_sound (R : renv) (st : state) (a : aexp) :
  in_env R st -> forall r, arange R a = Some r -> within r (aeval st a).
Proof.
  intros HR.
  induction a as [n | x | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa b IHb];
    intros t Ht; cbn [arange aeval] in Ht |- *.
  - injection Ht as <-. unfold within. simpl. lia.
  - apply HR. exact Ht.
  - destruct (lift_range_some _ _ _ _ Ht) as [r [s [E1 [E2 ->]]]].
    specialize (IHa r E1). specialize (IHb s E2). unfold within, add_range in *. simpl. lia.
  - destruct (lift_range_some _ _ _ _ Ht) as [r [s [E1 [E2 ->]]]].
    specialize (IHa r E1). specialize (IHb s E2). unfold within, sub_range in *. simpl. lia.
  - destruct (lift_range_some _ _ _ _ Ht) as [r [s [E1 [E2 ->]]]].
    specialize (IHa r E1). specialize (IHb s E2). unfold within, mul_range in *. simpl.
    apply mul_between; assumption.
  - destruct (lift_range_some _ _ _ _ Ht) as [r [s [E1 [E2 ->]]]].
    specialize (IHa r E1). pose proof (div_abs_le (aeval st a) (aeval st b)).
    unfold within, div_range in *. simpl. lia.
Qed.

(**md ## Realizing a check

`aeval_at k` computes an expression with every value, intermediates included, reduced to the
representation `k`, as two's-complement hardware reduces it. A value the representation holds is
unchanged, and any other wraps. A check that the compiler cannot settle runs in some
representation, and this is the reading it runs in.
*)

(** A representation with a width that holds at least its sign. *)
Definition sane (k : rep) : Prop := if signed k then 1 <= width k else 0 <= width k.

(** A value reduced to a representation. *)
Definition wrap (k : rep) (v : Z) : Z :=
  if signed k then (v + 2 ^ (width k - 1)) mod 2 ^ width k - 2 ^ (width k - 1)
  else v mod 2 ^ width k.

Lemma wrap_exact (k : rep) (v : Z) : sane k -> within (held k) v -> wrap k v = v.
Proof.
  unfold sane, within, held, wrap. destruct (signed k); cbn [fst snd]; intros Hw H.
  - assert (E : 2 ^ width k = 2 * 2 ^ (width k - 1)).
    { replace (width k) with (Z.succ (width k - 1)) at 1 by lia.
      rewrite Z.pow_succ_r by lia. reflexivity. }
    rewrite Z.mod_small by lia. lia.
  - apply Z.mod_small. lia.
Qed.

(** The value of an arithmetic expression computed in the representation [k]. *)
Fixpoint aeval_at (k : rep) (st : state) (a : aexp) : Z :=
  wrap k (match a with
          | ANum n => n
          | AVar x => st x
          | AAdd a b => aeval_at k st a + aeval_at k st b
          | ASub a b => aeval_at k st a - aeval_at k st b
          | AMul a b => aeval_at k st a * aeval_at k st b
          | ADiv a b => aeval_at k st a / aeval_at k st b
          end).

(** The value of a Boolean expression computed in the representation [k]. *)
Fixpoint beval_at (k : rep) (st : state) (b : bexp) : bool :=
  match b with
  | BTrue => true
  | BFalse => false
  | BEq a c => Z.eqb (aeval_at k st a) (aeval_at k st c)
  | BLe a c => Z.leb (aeval_at k st a) (aeval_at k st c)
  | BLt a c => Z.ltb (aeval_at k st a) (aeval_at k st c)
  | BNot b => negb (beval_at k st b)
  | BAnd b c => beval_at k st b && beval_at k st c
  | BOr b c => beval_at k st b || beval_at k st c
  end.

(** Every intermediate of an arithmetic expression has a range inside [t]. *)
Fixpoint afits (t : range) (R : renv) (a : aexp) : bool :=
  match arange R a with Some r => insideb r t | None => false end &&
  match a with
  | ANum _ | AVar _ => true
  | AAdd a1 a2 | ASub a1 a2 | AMul a1 a2 | ADiv a1 a2 => afits t R a1 && afits t R a2
  end.

(** Every intermediate of a Boolean expression has a range inside [t]. *)
Fixpoint bfits (t : range) (R : renv) (b : bexp) : bool :=
  match b with
  | BTrue | BFalse => true
  | BEq a c | BLe a c | BLt a c => afits t R a && afits t R c
  | BNot b => bfits t R b
  | BAnd b c | BOr b c => bfits t R b && bfits t R c
  end.

Lemma node_exact (k : rep) (R : renv) (st : state) (a : aexp) (r : range) :
  sane k -> in_env R st -> arange R a = Some r -> insideb r (held k) = true ->
  wrap k (aeval st a) = aeval st a.
Proof.
  intros Hk HR Ha Hr. apply wrap_exact; [exact Hk |].
  apply (within_inside r); [apply (range_analysis_is_sound R st a HR r Ha) |].
  apply insideb_inside. exact Hr.
Qed.

Lemma aeval_at_exact (k : rep) (R : renv) (st : state) (a : aexp) :
  sane k -> in_env R st -> afits (held k) R a = true -> aeval_at k st a = aeval st a.
Proof.
  intros Hk HR.
  induction a as [n | x | a1 IH1 a2 IH2 | a1 IH1 a2 IH2 | a1 IH1 a2 IH2 | a1 IH1 a2 IH2];
    intros H; cbn [afits] in H; cbn [aeval_at];
    destruct (arange R _) as [r |] eqn:Er in H; try discriminate H;
    apply andb_true_iff in H as [Hr Hs].
  1-2: exact (node_exact k R st _ r Hk HR Er Hr).
  all: apply andb_true_iff in Hs as [H1 H2]; rewrite (IH1 H1), (IH2 H2);
       exact (node_exact k R st _ r Hk HR Er Hr).
Qed.

(**md
**A check whose every intermediate is held by its representation computes its exact value.**

So the realization of a check agrees with the contract it tests, in every state that keeps the
known ranges, and nothing about the check needs to be proved again in bit-vector arithmetic.

- [k:] the representation the check runs in.
- [R:] the known ranges at the check.
*)
Theorem realization_is_exact (k : rep) (R : renv) (st : state) (b : bexp) :
  sane k -> in_env R st -> bfits (held k) R b = true -> beval_at k st b = beval st b.
Proof.
  intros Hk HR.
  induction b as [| | a c | a c | a c | b IHb | b IHb c IHc | b IHb c IHc];
    intros H; cbn [bfits] in H; cbn [beval_at beval]; try reflexivity.
  1-3: apply andb_true_iff in H as [Ha Hc];
       rewrite (aeval_at_exact k R st a Hk HR Ha), (aeval_at_exact k R st c Hk HR Hc);
       reflexivity.
  - rewrite (IHb H). reflexivity.
  - apply andb_true_iff in H as [H1 H2]. rewrite (IHb H1), (IHc H2). reflexivity.
  - apply andb_true_iff in H as [H1 H2]. rewrite (IHb H1), (IHc H2). reflexivity.
Qed.

(**md ## The capacity of a check

The capacity is the representation of the hull of every intermediate's range: the one register
width, chosen once for the whole check, that §7.1 asks to cover every intermediate. It is computed
by one pass over the check, from the ranges the facts give, with no solver.
*)

(** The smallest range holding two ranges. *)
Definition hull (r s : range) : range := (Z.min (fst r) (fst s), Z.max (snd r) (snd s)).

(** The hull of the ranges of every intermediate of an arithmetic expression. *)
Fixpoint ahull (R : renv) (a : aexp) : option range :=
  match a with
  | ANum _ | AVar _ => arange R a
  | AAdd a1 a2 | ASub a1 a2 | AMul a1 a2 | ADiv a1 a2 =>
      match arange R a, ahull R a1, ahull R a2 with
      | Some r, Some s1, Some s2 => Some (hull r (hull s1 s2))
      | _, _, _ => None
      end
  end.

(** The hull of the ranges of every intermediate of a Boolean expression. *)
Fixpoint bhull (R : renv) (b : bexp) : option range :=
  match b with
  | BTrue | BFalse => Some (0, 0)
  | BEq a c | BLe a c | BLt a c => lift_range hull (ahull R a) (ahull R c)
  | BNot b => bhull R b
  | BAnd b c | BOr b c => lift_range hull (bhull R b) (bhull R c)
  end.

(** The capacity of a check: the representation of the hull of its intermediates. *)
Definition capacity (R : renv) (b : bexp) : option rep := option_map rep_of (bhull R b).

Lemma inside_hull_l (r s : range) : inside r (hull r s).
Proof. unfold inside, hull. simpl. lia. Qed.

Lemma inside_hull_r (r s : range) : inside s (hull r s).
Proof. unfold inside, hull. simpl. lia. Qed.

Lemma hull_least (r s t : range) : inside r t -> inside s t -> inside (hull r s) t.
Proof. unfold inside, hull. simpl. lia. Qed.

Lemma ahull_fits (R : renv) (a : aexp) :
  forall h t, ahull R a = Some h -> inside h t -> afits t R a = true.
Proof.
  induction a as [n | x | a1 IH1 a2 IH2 | a1 IH1 a2 IH2 | a1 IH1 a2 IH2 | a1 IH1 a2 IH2];
    intros h t Hh Ht; cbn [ahull] in Hh; cbn [afits].
  1-2: rewrite Hh; rewrite (inside_insideb h t Ht); reflexivity.
  all: destruct (arange R _) as [r |]; [| discriminate Hh];
       destruct (ahull R a1) as [s1 |] eqn:E1; [| discriminate Hh];
       destruct (ahull R a2) as [s2 |] eqn:E2; [| discriminate Hh];
       injection Hh as <-;
       rewrite (inside_insideb r t (inside_trans _ _ _ (inside_hull_l _ _) Ht));
       rewrite (IH1 s1 t eq_refl (inside_trans _ _ _ (inside_trans _ _ _ (inside_hull_l _ _)
                                                  (inside_hull_r _ _)) Ht));
       rewrite (IH2 s2 t eq_refl (inside_trans _ _ _ (inside_trans _ _ _ (inside_hull_r _ _)
                                                  (inside_hull_r _ _)) Ht));
       reflexivity.
Qed.

Lemma bhull_fits (R : renv) (b : bexp) :
  forall h t, bhull R b = Some h -> inside h t -> bfits t R b = true.
Proof.
  induction b as [| | a c | a c | a c | b IHb | b IHb c IHc | b IHb c IHc];
    intros h t Hh Ht; cbn [bhull] in Hh; cbn [bfits]; try reflexivity.
  1-3: destruct (lift_range_some _ _ _ _ Hh) as [r [s [E1 [E2 ->]]]];
       rewrite (ahull_fits R a r t E1 (inside_trans _ _ _ (inside_hull_l _ _) Ht)),
               (ahull_fits R c s t E2 (inside_trans _ _ _ (inside_hull_r _ _) Ht));
       reflexivity.
  - apply (IHb h t Hh Ht).
  - destruct (lift_range_some _ _ _ _ Hh) as [r [s [E1 [E2 ->]]]].
    rewrite (IHb r t E1 (inside_trans _ _ _ (inside_hull_l _ _) Ht)),
            (IHc s t E2 (inside_trans _ _ _ (inside_hull_r _ _) Ht)).
    reflexivity.
  - destruct (lift_range_some _ _ _ _ Hh) as [r [s [E1 [E2 ->]]]].
    rewrite (IHb r t E1 (inside_trans _ _ _ (inside_hull_l _ _) Ht)),
            (IHc s t E2 (inside_trans _ _ _ (inside_hull_r _ _) Ht)).
    reflexivity.
Qed.

Lemma ahull_least (R : renv) (a : aexp) :
  forall h t, ahull R a = Some h -> afits t R a = true -> inside h t.
Proof.
  induction a as [n | x | a1 IH1 a2 IH2 | a1 IH1 a2 IH2 | a1 IH1 a2 IH2 | a1 IH1 a2 IH2];
    intros h t Hh Ht; cbn [ahull] in Hh; cbn [afits] in Ht.
  1-2: rewrite Hh in Ht; apply andb_true_iff in Ht as [Ht _]; apply insideb_inside; exact Ht.
  all: destruct (arange R _) as [r |]; [| discriminate Hh];
       destruct (ahull R a1) as [s1 |] eqn:E1; [| discriminate Hh];
       destruct (ahull R a2) as [s2 |] eqn:E2; [| discriminate Hh];
       injection Hh as <-;
       apply andb_true_iff in Ht as [Hr Hs]; apply andb_true_iff in Hs as [H1 H2];
       apply hull_least; [apply insideb_inside; exact Hr |];
       apply hull_least; [apply (IH1 s1 t eq_refl H1) | apply (IH2 s2 t eq_refl H2)].
Qed.

Lemma bhull_least (R : renv) (b : bexp) :
  forall h t, bhull R b = Some h -> bfits t R b = true -> (fst t <= 0 <= snd t) -> inside h t.
Proof.
  induction b as [| | a c | a c | a c | b IHb | b IHb c IHc | b IHb c IHc];
    intros h t Hh Ht Hz; cbn [bhull] in Hh; cbn [bfits] in Ht.
  1-2: injection Hh as <-; unfold inside; simpl; lia.
  1-3: destruct (lift_range_some _ _ _ _ Hh) as [r [s [E1 [E2 ->]]]];
       apply andb_true_iff in Ht as [H1 H2];
       apply hull_least; [apply (ahull_least R a r t E1 H1) | apply (ahull_least R c s t E2 H2)].
  - apply (IHb h t Hh Ht Hz).
  - destruct (lift_range_some _ _ _ _ Hh) as [r [s [E1 [E2 ->]]]].
    apply andb_true_iff in Ht as [H1 H2].
    apply hull_least; [apply (IHb r t E1 H1 Hz) | apply (IHc s t E2 H2 Hz)].
  - destruct (lift_range_some _ _ _ _ Hh) as [r [s [E1 [E2 ->]]]].
    apply andb_true_iff in Ht as [H1 H2].
    apply hull_least; [apply (IHb r t E1 H1 Hz) | apply (IHc s t E2 H2 Hz)].
Qed.

Lemma rep_of_sane (r : range) : sane (rep_of r).
Proof.
  unfold sane, rep_of, bits. cbn [signed width].
  destruct (fst r <? 0).
  - pose proof (Z.log2_up_nonneg (Z.max (- fst r) (snd r + 1))). lia.
  - apply Z.log2_up_nonneg.
Qed.

(**md
**A check computed in its capacity computes its exact value.**

In every state that keeps the ranges the facts give, the check run in the representation its
capacity names agrees with the contract it tests. So a check costs one test in a register of the
capacity's width, and needs no proof of its own that its arithmetic does not overflow.

- [R:] the known ranges at the check.
- [b:] the check.
*)
Theorem check_at_capacity_is_exact (R : renv) (b : bexp) (k : rep) :
  capacity R b = Some k -> forall st, in_env R st -> beval_at k st b = beval st b.
Proof.
  unfold capacity. intros H st HR.
  destruct (bhull R b) as [h |] eqn:Eh; [| discriminate H]. injection H as <-.
  apply (realization_is_exact (rep_of h) R st b (rep_of_sane h) HR).
  apply (bhull_fits R b h _ Eh (width_covers_range h)).
Qed.

Lemma held_has_zero (k : rep) : sane k -> fst (held k) <= 0 <= snd (held k).
Proof.
  unfold sane, held. destruct (signed k); cbn [fst snd]; intros Hw.
  - pose proof (Z.pow_pos_nonneg 2 (width k - 1) ltac:(lia) ltac:(lia)). lia.
  - pose proof (Z.pow_pos_nonneg 2 (width k) ltac:(lia) Hw). lia.
Qed.

Lemma ahull_nonempty (R : renv) (st : state) (a : aexp) :
  in_env R st -> forall h, ahull R a = Some h -> fst h <= snd h.
Proof.
  intros HR. destruct a; intros h Hh; cbn [ahull] in Hh.
  1-2: pose proof (range_analysis_is_sound R st _ HR h Hh); unfold within in *; lia.
  all: destruct (arange R _) as [r |] eqn:Er; [| discriminate Hh];
       destruct (ahull R a1) as [s1 |]; [| discriminate Hh];
       destruct (ahull R a2) as [s2 |]; [| discriminate Hh];
       injection Hh as <-;
       pose proof (range_analysis_is_sound R st _ HR r Er) as Hw;
       unfold within, hull in *; simpl; lia.
Qed.

Lemma bhull_nonempty (R : renv) (st : state) (b : bexp) :
  in_env R st -> forall h, bhull R b = Some h -> fst h <= snd h.
Proof.
  intros HR. induction b as [| | a c | a c | a c | b IHb | b IHb c IHc | b IHb c IHc];
    intros h Hh; cbn [bhull] in Hh.
  1-2: injection Hh as <-; simpl; lia.
  1-3: destruct (lift_range_some _ _ _ _ Hh) as [r [s [E1 [E2 ->]]]];
       pose proof (ahull_nonempty R st a HR r E1); unfold hull; simpl; lia.
  - apply (IHb h Hh).
  - destruct (lift_range_some _ _ _ _ Hh) as [r [s [E1 [E2 ->]]]].
    pose proof (IHb r E1). unfold hull. simpl. lia.
  - destruct (lift_range_some _ _ _ _ Hh) as [r [s [E1 [E2 ->]]]].
    pose proof (IHb r E1). unfold hull. simpl. lia.
Qed.

(**md
**No narrower representation of the same signedness holds every intermediate of a check.**

So the capacity is the cheapest single register a check can be computed in without wrapping, and
its width is what the check costs in emitted storage.

- [R:] the known ranges, kept by some state.
- [b:] the check.
- [k':] any representation that holds every intermediate.
*)
Theorem capacity_is_least (R : renv) (b : bexp) (k k' : rep) (st : state) :
  capacity R b = Some k -> in_env R st -> sane k' -> signed k' = signed k ->
  bfits (held k') R b = true -> width k <= width k'.
Proof.
  unfold capacity. intros H HR Hk' Hs Hf.
  destruct (bhull R b) as [h |] eqn:Eh; [| discriminate H]. injection H as <-.
  pose proof (bhull_least R b h (held k') Eh Hf (held_has_zero k' Hk')) as Hin.
  destruct k' as [s w]. cbn [signed width rep_of] in *. subst s.
  apply width_is_least; [apply (bhull_nonempty R st b HR h Eh) | | exact Hin].
  unfold sane in Hk'. cbn [signed width] in Hk'. destruct (fst h <? 0); lia.
Qed.

(**md ## A check computed in its operands' width

The example of §7.1: two operands in `[0, 255]`, and the check that their sum fits a byte. The sum
is in `[0, 510]`, so the check's capacity is nine unsigned bits. Computed in a byte, the operands'
own width, the sum wraps, and the check passes in every state. The exact check fails where both
operands are `200`.
*)

(** The operands. *)
Definition xv : var := 0%nat.
Definition yv : var := 1%nat.

(** Both operands are bytes. *)
Definition byte_ranges : renv := fun x => if Nat.leb x 1 then Some (0, 255) else None.

(** `x + y <= 255`. *)
Definition sum_fits_byte : bexp := BLe (AAdd (AVar xv) (AVar yv)) (ANum 255).

(** An unsigned byte. *)
Definition byte : rep := Rep false 8.

Lemma byte_ranges_kept : in_env byte_ranges (fun _ => 200).
Proof.
  intros x r H. unfold byte_ranges in H. destruct (Nat.leb x 1); [| discriminate H].
  injection H as <-. unfold within. simpl. lia.
Qed.

(**md
**The check that two bytes sum to a byte needs nine bits, and computed in a byte it never fails.**

So a check computed in the width of its operands is no check: it passes where the contract it
tests is false. This is why §7.1 asks capacity to cover the intermediates, and why defined
wrapping cannot stand in for exact arithmetic. The check computed in its capacity is exact by
`check_at_capacity_is_exact`.
*)
Theorem byte_check_in_a_byte_never_fails :
  capacity byte_ranges sum_fits_byte = Some (Rep false 9) /\
  (forall st, beval_at byte st sum_fits_byte = true) /\
  in_env byte_ranges (fun _ => 200) /\ beval (fun _ => 200) sum_fits_byte = false.
Proof.
  split; [vm_compute; reflexivity |].
  split; [| split; [exact byte_ranges_kept | reflexivity]].
  intros st. cbn. apply Z.leb_le.
  match goal with |- ?v mod ?m <= _ => pose proof (Z.mod_pos_bound v m ltac:(reflexivity)) end.
  lia.
Qed.

(**md ## Reading a contract at a width

The alternative to exact contracts is to read a contract in the width of the values it mentions.
Then `x < x + 1`, which is true of every integer, is false at the top of the representation, and a
prover must reason about bit-vectors, in `QF_BV` rather than `QF_LIA`. The platform-predicate
fragment excludes fixed-width arithmetic, and its integer arithmetic is mathematical.
*)

(** `x < x + 1`. *)
Definition below_successor : bexp := BLt (AVar xv) (AAdd (AVar xv) (ANum 1)).

(**md
**A contract true of every integer is false at the top of a byte and of a signed 32-bit word.**
*)
Theorem wrapping_contract_is_false :
  (forall st, beval st below_successor = true) /\
  beval_at byte (fun _ => 255) below_successor = false /\
  beval_at (Rep true 32) (fun _ => 2147483647) below_successor = false.
Proof.
  split; [intros st; simpl; apply Z.ltb_lt; lia |].
  split; vm_compute; reflexivity.
Qed.

(**md ## A boundary is a requirement

A value written to a representation a declaration fixes must be held by it. That is a primitive
operation of [Language](Clef.RFC0004.Language.html) whose requirement is coverage, written in exact
arithmetic. The elaborator settles it from its facts, checks it, or refuses the program, by the
rules it applies to every requirement. `CCS8012` is a hard error, so the policy that applies is
`Reject`.

The facts that settle coverage are range facts, `lo <= x && x <= hi`. A `require` gives them to the
body, a guard to its branch. `range_prover` reads them and settles coverage by interval analysis:
one pass over the value's expression, and no solver.
*)

(** The obligation of a write of [a] to the representation [k]: `lo <= a && a <= hi`. *)
Definition covered (k : rep) (a : aexp) : bexp :=
  BAnd (BLe (ANum (fst (held k))) a) (BLe a (ANum (snd (held k)))).

(** A write of [a] to [x], whose representation a declaration fixes at [k]. *)
Definition boundary_write (x : var) (k : rep) (a : aexp) : stmt := SPrim x (covered k a) a.

(** The range fact `lo <= x && x <= hi`. *)
Definition bounds (x : var) (lo hi : Z) : bexp :=
  BAnd (BLe (ANum lo) (AVar x)) (BLe (AVar x) (ANum hi)).

(** The range a fact gives a variable, when it is a range fact. *)
Definition range_fact (g : bexp) : option (var * range) :=
  match g with
  | BAnd (BLe (ANum lo) (AVar x)) (BLe (AVar y) (ANum hi)) =>
      if Nat.eqb x y then Some (x, (lo, hi)) else None
  | _ => None
  end.

(** The ranges a list of facts gives: the first range fact about each variable. *)
Fixpoint ranges_of (G : list bexp) : renv :=
  match G with
  | [] => fun _ => None
  | g :: G' =>
      match range_fact g with
      | Some (x, r) => fun y => if Nat.eqb y x then Some r else ranges_of G' y
      | None => ranges_of G'
      end
  end.

Lemma range_fact_sound (g : bexp) (x : var) (r : range) (st : state) :
  range_fact g = Some (x, r) -> beval st g = true -> within r (st x).
Proof.
  intros H Hg. unfold range_fact in H;
    repeat (match type of H with
            | context [match ?e with _ => _ end] => destruct e eqn:?; cbv beta iota in H;
                                                     try discriminate H
            end).
  injection H as <- <-.
  match goal with E : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in E; subst end.
  simpl in Hg. apply andb_true_iff in Hg as [H1 H2]. apply Z.leb_le in H1, H2.
  unfold within. simpl. lia.
Qed.

(** The ranges the facts give are kept by every state the facts describe. *)
Lemma ranges_of_sound (st : state) (G : list bexp) : holds st G -> in_env (ranges_of G) st.
Proof.
  induction G as [| g G IH]; intros H y r Hy; simpl in Hy; [discriminate Hy |].
  apply holds_cons in H as [Hg HG].
  destruct (range_fact g) as [[x s] |] eqn:E.
  - destruct (Nat.eqb y x) eqn:Ey.
    + injection Hy as <-. apply Nat.eqb_eq in Ey. subst. apply (range_fact_sound g x s st E Hg).
    + apply (IH HG y r Hy).
  - apply (IH HG y r Hy).
Qed.

(** Interval analysis as a prover: accept `lo <= a && a <= hi` when the range the facts give [a]
    lies inside `[lo, hi]`. *)
Definition range_prover : prover :=
  fun G b =>
    match b with
    | BAnd (BLe (ANum lo) a) (BLe a' (ANum hi)) =>
        if aexp_eq_dec a a' then
          match arange (ranges_of G) a with
          | Some r => (lo <=? fst r) && (snd r <=? hi)
          | None => false
          end
        else false
    | _ => false
    end.

(**md
**Interval analysis over range facts is a sound prover.**
*)
Theorem range_prover_sound : sound range_prover.
Proof.
  intros G b st H HG. unfold range_prover in H.
  repeat (match type of H with
          | context [match ?e with _ => _ end] => destruct e eqn:?; cbv beta iota in H;
                                                   try discriminate H
          end).
  subst.
  match goal with
  | Ea : arange (ranges_of G) ?a = Some ?r |- _ =>
      pose proof (range_analysis_is_sound _ st a (ranges_of_sound st G HG) r Ea) as Hw
  end.
  simpl. apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1, H2.
  unfold within in Hw. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

(** Interval analysis, then constant folding. *)
Definition bound_prover : prover := fun G b => range_prover G b || fold_prover G b.

Lemma bound_prover_sound : sound bound_prover.
Proof.
  intros G b st H HG. unfold bound_prover in H. apply orb_true_iff in H as [H | H].
  - apply (range_prover_sound G b st H HG).
  - apply (fold_prover_sound G b st H HG).
Qed.

(**md ## A requirement that sizes a boundary

The function at the head of this module. It requires `0 <= x && x <= 100` and writes `x + x` to a
byte. The `require` is a range fact, so `x + x` is in `[0, 200]`, which a byte holds, and §3 gives
the value eight bits. The call `x := 50; double ()` is settled by constant folding.
*)

(** The variable the result is written to. *)
Definition outv : var := 1%nat.

(** `x + x`. *)
Definition twice : aexp := AAdd (AVar xv) (AVar xv).

(** `0 <= x && x <= 100`. *)
Definition double_pre : bexp := bounds xv 0 100.

(** `out <- x + x`, where `out` is a byte. *)
Definition double_body : stmt := boundary_write outv byte twice.

Definition double : fdecl := Fdecl double_body double_pre BTrue [outv].

Definition doubling : program := fun _ => double.

(** `x := k; double ()`. *)
Definition call_double (k : Z) : stmt := SSeq (SAssign xv (ANum k)) (SCall 0).

Lemma doubling_verified : verified bound_prover Reject doubling (fun _ => double_body).
Proof. intros f. vm_compute. reflexivity. Qed.

(**md
**A requirement that bounds a parameter settles a boundary write with no check, and sizes it.**

The range the `require` gives `x + x` is `[0, 200]`, and §3 selects an unsigned byte for it. Under
`Reject` the body and the call elaborate to themselves: nothing is checked and nothing is refused.
Every run of the emitted program executes no check and does not go wrong. So the hypotheses of
`elaborated_program_never_goes_wrong` are met by a boundary write, and its conclusion is not
empty.
*)
Theorem bounded_requirement_sizes_the_boundary :
  arange (ranges_of [double_pre]) twice = Some (0, 200) /\ rep_of (0, 200) = byte /\
  elab bound_prover Reject doubling [] (call_double 50) =
    Some (call_double 50, [BTrue; BEq (AVar xv) (ANum 50)]) /\
  forall st o n, exec (target doubling (fun _ => double_body)) (call_double 50) st o n ->
    n = 0%nat /\ o <> Wrong.
Proof.
  assert (E : elab bound_prover Reject doubling [] (call_double 50) =
                Some (call_double 50, [BTrue; BEq (AVar xv) (ANum 50)]))
    by (vm_compute; reflexivity).
  split; [reflexivity | split; [reflexivity | split; [exact E |]]].
  intros st o n H. split.
  - apply (no_checks_none_run (target doubling (fun _ => double_body)) (call_double 50) st o n);
      [intros f; reflexivity | reflexivity | exact H].
  - apply (elaborated_program_never_goes_wrong bound_prover Reject doubling _ bound_prover_sound
             doubling_verified _ _ _ _ E st o n (holds_nil st) H).
Qed.

(** The same body with no requirement. *)
Definition unbounded : program := fun _ => Fdecl double_body BTrue BTrue [outv].

(**md
**Without the requirement, the boundary write is refused.**

The facts give `x` no range, so neither interval analysis nor folding settles coverage, and
`Reject` refuses the body. That is §6: a range that cannot be observed is an error, and the
compiler does not guess a width.
*)
Theorem unbounded_boundary_write_refused : elab_fun bound_prover Reject unbounded 0 = None.
Proof. vm_compute. reflexivity. Qed.

(** The same body under `0 <= x && x <= 1000`. *)
Definition loose : program := fun _ => Fdecl double_body (bounds xv 0 1000) BTrue [outv].

(**md
**With a looser requirement, the write is refused, or checked in eleven bits.**

`x + x` is then in `[0, 2000]`, which a byte does not hold, so `Reject` refuses the body. `Check`
emits one check before the write, and its capacity is eleven bits: the check costs a wider
register than the value it guards.
*)
Theorem checked_boundary_needs_eleven_bits :
  elab_fun bound_prover Reject loose 0 = None /\
  elab_fun bound_prover Check loose 0 = Some (SSeq (SAssert (covered byte twice)) double_body) /\
  capacity (ranges_of [bounds xv 0 1000]) (covered byte twice) = Some (Rep false 11).
Proof. split; [| split]; vm_compute; reflexivity. Qed.
