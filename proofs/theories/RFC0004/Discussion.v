(**md # Discussion

## What the proofs cover

The model of [Language](Clef.RFC0004.Language.html) has integer variables, pure expressions whose
division is total, primitive operations with requirements, sequencing, branches, loops with
invariants, `prove`, an executable check, and calls to functions that carry `require`, `ensure`
and `modifies`. Calls may be recursive. Arguments pass through shared variables. Its semantics
counts the checks a run executes. [Definedness](Clef.RFC0004.Definedness.html) reads the same
programs with division undefined at zero, which is what they mean.
[Collections](Clef.RFC0004.Collections.html) and [Purity](Clef.RFC0004.Purity.html) add two
smaller models of their own: lists with function values that carry contracts, and a
contract-expression language with division and output. [Width](Clef.RFC0004.Width.html) computes
checks in fixed-width representations that wrap, and treats a write to a declared representation
as a requirement. [Incremental](Clef.RFC0004.Incremental.html) compares a program before and after
an edit, and reuses verdicts between compilations.

The costs are counted in the model's units. Emitted instructions are executed checks, emitted
storage is checks and statement nodes, compiler storage is facts, expression nodes and
environments, and compiler work is obligations and stage costs. None of these is a machine
instruction, a byte or a second, with one exception: [Width](Clef.RFC0004.Width.html) measures the
register a check is computed in, in bits. Every theorem below is about these units.

| Claim | Status |
|---|---|
| The emitted program never runs an operation outside its requirement, through loops, calls and recursive calls | Proved: `elaborated_program_never_goes_wrong` |
| Inserting and removing checks changes no run, except to trap where the source would go wrong | Proved: `elaboration_only_turns_wrong_into_trap` |
| A stronger prover never emits more checks, and never makes a run execute more | Proved: `stronger_prover_emits_fewer_checks`, `stronger_prover_never_executes_more_checks` |
| Refusing unsettled obligations adds no check; checking them adds at most one per site; where both accept, they emit the same program | Proved: `reject_adds_no_checks`, `check_policy_cost_bound`, `check_agrees_with_reject` |
| A declared requirement costs no check at a constant call; a validation function costs one on every call | Proved for `getAt`: `declared_requirement_costs_nothing_at_a_constant_call`, `validation_function_checks_every_call` |
| A constant outside the requirement is refused, or trapped under the check policy | Proved for `getAt`: `out_of_range_constant_is_refused` |
| A guard settles a requirement; one check settles later uses; a `modifies` clause saves a check | Proved for one caller each: `guard_settles_the_requirement`, `one_check_serves_later_uses`, `modifies_clause_saves_a_check` |
| Constant folding is a sound prover | Proved: `fold_prover_sound` |
| The cascade of discharge stages is sound | Proved: `cascade_sound`, `const_stage_sound`, `fact_stage_sound` |
| A constant obligation is decided by its first stage and never reaches a solver | Proved: `closed_obligations_never_reach_a_solver`, `constant_call_sites_are_decided` |
| A refuted requirement goes wrong wherever it is reached | Proved: `refuted_requirement_goes_wrong` |
| Stage order changes cost and not strength | Proved: `stage_order_changes_cost_not_strength` |
| A cheap stage first pays exactly when its cost per obligation is covered by what it saves | Proved, with the exact cost equations: `cheap_stage_first_pays` |
| An unsettled obligation is a false one | Refuted: `unknown_is_not_refuted_falsified` |
| The inferred requirement is sound and the weakest | Proved for loop-free, call-free bodies: `inferred_requirement_sound`, `inferred_requirement_weakest` |
| A declared requirement that verifies implies the inferred one, and can reject callers the body would serve | Proved: `declared_requirement_is_stronger`, `declared_requirement_rejects_callers` |
| An inferred requirement stored as a tree doubles with each branch; stored as a graph it grows by a constant | Proved for a chain of branches: `inferred_tree_exponential`, `inferred_graph_linear` |
| A requirement inside a branch is exported as an implication | Proved: `branch_requirement_is_implication` |
| A stored contract pays from the second call site, and costs more with one | Proved in a cost model: `stored_contract_pays_from_two_sites`, `stored_contract_single_site_costs_more` |
| A path-exact analysis keeps `2^k` distinct environments after `k` branches | Proved: `path_environments_double` |
| The interval hull is sound and least, and proves bounds both paths share | Proved: `hull_is_sound`, `hull_is_least`, `hull_proves_the_shared_bound` |
| The hull keeps every fact both paths share | Refuted: `hull_is_exact_falsified` |
| A disjunctive join is exact, and grows with the number of paths | Proved: `disjunctive_join_exact`, `disjunctive_join_grows` |
| The contract of `map` is its argument's contract at every element | Proved: `map_contract_is_parametric`, `checked_map_agrees` |
| `filter` establishes a quantified fact that removes every check of a following `map` | Proved: `filter_establishes_forall`, `map_after_filter_needs_no_checks`, `divide_needs_filter` |
| Element facts cost one per element, and no finite set of them serves every length | Proved: `element_facts_grow_with_length`. Refuted: `element_facts_suffice_falsified` |
| An invariant settles a loop with three obligations, for any iteration count | Proved: `invariant_rule_sound`, `invariant_rule_safe`, `counting_loop_by_invariant` |
| Unrolling grows linearly with its depth, and settles no unbounded loop | Proved: `unrolling_grows`. Refuted: `bounded_unrolling_falsified` |
| A decreasing measure makes a recursive contract total | Proved: `measure_gives_termination` |
| A partially correct contract can serve as a lemma | Refuted: `partial_contract_as_fact_falsified`, with `no_run_of_loop` |
| A predicate may be defined as its own negation | Refuted: `self_negating_predicate_falsified` |
| A requirement that holds may be erased whatever it does | Refuted: `effectful_requirement_erasure_falsified`. Proved for requirements without output: `silent_requirement_erasable` |
| Requirements checked in order, each guarded by those before it, are defined | Proved: `ordered_requirements_defined`, `guarded_requirement_defined`. Refuted without the guard: `undefined_requirement_falsified` |
| A proof obligation over the core language has no run-time form | Proved: `pure_total_requirements_erasable`, `core_contracts_are_language_expressions` |
| The elaborator, reasoning in total arithmetic, is sound for what a program means when every expression is defined: the emitted program never goes wrong and refines the source, with division undefined at zero | Proved: `defined_programs_agree`, `defined_contracts_never_go_wrong`, `defined_contracts_refine`. Met by a function whose `require` divides, elaborated with no check: `dividing_requirement_costs_nothing` |
| The same holds for every program | Refuted: `never_wrong_without_the_rule_falsified`, `refinement_without_the_rule_falsified`. The elaborator emits a check that divides by zero (`emitted_check_divides_by_zero`), and constant folding proves a contract with no value (`folding_proves_an_undefined_contract`) |
| A pass over the syntax decides definedness, with no solver | Proved: `checked_contracts_are_defined`, which accepts `x <> 0 && 10 / x > 2` and refuses `10 / x > 2` (`unguarded_requirement_refused`) |
| The syntactic rule accepts every defined contract | Refuted: `syntactic_rule_is_incomplete` |
| A prover settles definedness through a definedness condition that is exact | Proved: `definedness_condition_is_exact`, `proved_definedness_is_definedness` |
| A requirement reading a random source is a contract | Refuted: `random_requirement_falsified` |
| The width of §3 holds its range and is the least that does; interval analysis is sound | Proved: `width_covers_range`, `width_is_least`, `range_analysis_is_sound` |
| A check computed in its capacity is exact, and no narrower representation holds its intermediates | Proved: `check_at_capacity_is_exact`, `capacity_is_least`, `realization_is_exact` |
| A check computed in its operands' width tests its contract | Refuted: the check that two bytes sum to a byte needs nine bits, and computed in a byte it never fails (`byte_check_in_a_byte_never_fails`) |
| A contract read at the width of its values means what it says | Refuted: `x < x + 1` is false at the top of a byte and of a signed 32-bit word (`wrapping_contract_is_false`) |
| A write to a declared representation is settled with no check where a range fact bounds the value, and refused where none does | Proved: `range_prover_sound`, and for `double`: `bounded_requirement_sizes_the_boundary`, `unbounded_boundary_write_refused`, `checked_boundary_needs_eleven_bits` |
| Elaborating a function reads only its declaration and its callees' contracts | Proved: `elaboration_reads_only_contracts` |
| An edit to a body re-elaborates that function; an edit to a contract re-elaborates it and its direct callers | Proved: `body_edit_reelaborates_one_function`, `contract_edit_reaches_only_direct_callers`, `recompiling_one_body_suffices`, `recompiling_the_affected_functions_suffices`. Met by a two-function program: `body_edit_recompiles_one_function`, `contract_edit_recompiles_its_callers` |
| Under the join of call sites, one new caller changes the width of the shared body; under a `require`, it does not | Proved for `double`: `joined_width_moves_with_its_callers` |
| Every fact comes from a node of the body or a callee's `ensure`, at most three per node | Proved: `facts_have_origins`, `body_facts_have_origins`, `origins_read_only_contracts`, `provenance_is_linear` |
| Stored verdicts, used only where their premises are facts, are sound in every later compilation and add no check | Proved: `reused_verdicts_are_sound`, `reused_evidence_never_goes_wrong`, `reuse_never_adds_a_check` |
| A verdict read at a width survives a change of width | Refuted: `wrapped_verdict_goes_stale`. Read exactly, it does: `exact_verdict_survives_resizing` |
| The cost units of the model match instructions and bytes of the Clef compiler | Not proved. A check is counted as one unit, and solver time is a cost the model is given, not one it measures. The bits of a check's register are the one unit that matches hardware |
| Heap, aliasing, closures and effects in the core language | Not modelled. Frames are over variables only |
| Loop invariants preserved across `i := i + 1` by the elaborator | Not modelled. The forward facts of [Elaboration](Clef.RFC0004.Elaboration.html) forget every fact about `i` at that write; a range analysis or a backward check keeps them |
| Inferred postconditions, inferred loop invariants and inferred `modifies` clauses | Not modelled. Inference covers loop-free, call-free bodies, and `modifies` is declared |
| `old E` and two-state postconditions | Not modelled |
| Evidence stored across compilations, and its invalidation when a contract changes | Proved in the model of [Incremental](Clef.RFC0004.Incremental.html), above. Not modelled: how verdicts are keyed and stored on disk, pending and refuted verdicts, and the revision identities of PHG §5.1 |
| Inferred requirements under incremental compilation | Argued, not proved. An inferred requirement depends on the bodies of callees, so an edit to one body could change the requirements of every transitive caller. [Inference](Clef.RFC0004.Inference.html) has no calls |
| Total correctness of elaborated programs | Not proved inside the elaborator. Partial correctness is proved there, and [Induction](Clef.RFC0004.Induction.html) proves what a measure adds separately |
| Calls inside a contract expression | Not modelled. Expressions have no calls. [Induction](Clef.RFC0004.Induction.html) shows that a partially correct contract used as a lemma proves false, which is why such a call needs `decreases` |
| Output inside the elaborator | Not modelled. The core semantics has no output, so the purity rule is proved only in the language of [Purity](Clef.RFC0004.Purity.html) |
| Definedness over the states where an expression is evaluated, rather than every state | Not modelled. The rule asks for every state, which is stronger, and decided once per expression |
| Fixed-width integers, and overflow inside a check | Proved in the model of [Width](Clef.RFC0004.Width.html), above. Contract arithmetic is exact, and widths belong to realizations |
| A width for each intermediate, and rounding up to a native word | Not modelled. A check is computed in one representation, as on a CPU (width inference §8). An FPGA can give each intermediate its own width, which costs less |
| Ranges carried through loops, calls and assignments by width inference | Not modelled. Ranges come from range facts and interval analysis over one expression, and the elaborator forgets a range fact when its variable is written |

No theorem here depends on an axiom or on a `Spec` module.

## How the design meets the specification

The research note
[Erasable contracts against the Clef sources](https://shayanhabibi.github.io/clef-rfc-research/research/contracts-and-proof-cost/)
reads the specification and the design documents against each idea. The chapters cited here are
the same at commit `0ad783d`, which RFCs 0001 to 0003 cite. The points that shape this RFC are
these.

- **Inference is already required, and declaration is already allowed.**
  [Conformance §6.1](https://clef-lang.com/spec/draft/conformance/#61-verification-evidence-and-composition)
  requires obligations from operations and admitted library contracts to be derived without
  annotation, and allows a domain requirement to be declared, provided the declaration only states
  the obligation and does not establish it. `require`, `ensure`, `prove` and `invariant` are all of
  this kind: each states an obligation, and the elaborator discharges or refuses it. None is taken
  as true on its word.
- **A run-time check may not stand in silently.**
  [Numeric Selection §10.5.2](https://clef-lang.com/spec/draft/numeric-selection/#1052-automatic-analysis-and-commitment)
  allows a check to establish a fact only where a contract permits the check and defines its
  failure, and [Platform Predicates §3](https://clef-lang.com/spec/draft/platform-predicates/#3-expression-fragment)
  forbids a run-time guard outright for its predicates. So `Reject` is the default policy, and
  `Check` applies only where the source asks for it: a written `check P`, or a contract that
  permits a check. `check_agrees_with_reject` shows the restriction costs nothing in a program the
  prover settles.
- **`assert` cannot be the bridge.** In Clef, `assert` runs only under `DEBUG` and is otherwise
  elided ([Assertion Expressions](https://clef-lang.com/spec/draft/expressions/#assertion-expressions)).
  A fact kept after an elided assertion would be assumed in a release build where nothing tested
  it. The always-active check this RFC needs is therefore a separate form, written `check` here.
- **Unsettled is not false.**
  [Program Hypergraph §3](https://clef-lang.com/spec/draft/program-hypergraph/#3-saturation)
  item 4 keeps a timed-out or unresolved obligation pending and lets it block what depends on it,
  and diagnoses a known contradiction. That is the three verdicts of
  [Discharge](Clef.RFC0004.Discharge.html), and `unknown_is_not_refuted_falsified` is why they must
  stay three.
- **Facts at joins must keep relations.**
  [Width Inference §2.1](https://clef-lang.com/spec/draft/width-inference/#21-relational-guards-and-immutable-values)
  requires a guard such as `count <= length - offset` to be kept as a relation, not as separate
  bounds, and item 5 of the saturation rules forbids weaker pairwise projections. The interval hull
  of [Paths](Clef.RFC0004.Paths.html) is the cheapest sound join and `hull_is_exact_falsified` shows
  what it loses, so the specification already rules it out as a replacement for a carried relation.
  It remains useful beside one.
- **Writes invalidate facts.** The same section invalidates a fact when a write, including one
  through an alias or a call, can change what it depends on. That is `kill` and `modifies` in the
  model. The specification has no `modifies` form, and the implementation infers may-write
  summaries, as the research note records.
- **Contract expressions have precedents.** Quotations are compile-time only and emit no code
  ([Quoted Expressions](https://clef-lang.com/spec/draft/expressions/#quoted-expressions)), quoted
  range laws are a total, terminating sub-language
  ([Numeric Selection §4](https://clef-lang.com/spec/draft/numeric-selection/#4-quoted-range-laws)),
  and the platform-predicate fragment excludes general calls and mutable bindings. These are the
  restrictions [Purity](Clef.RFC0004.Purity.html) argues for.
- **Division by zero is undecided, not false.** In the platform-predicate fragment a division by
  zero leaves the predicate undecided. That is the partial reading of
  [Definedness](Clef.RFC0004.Definedness.html), in which such a contract has no value and is neither
  proved nor refuted. The definedness rule is what keeps a contract from being undecided in any
  state.
- **Reuse carries premises.** Reused evidence must have its premises established at each use or
  kept as hypotheses (conformance §6.1, items 1 and 2). A stored contract is exactly that: the
  callee's `require` is the premise, discharged at every call. A stored verdict of
  [Incremental](Clef.RFC0004.Incremental.html) is the same: it is used only where its premises are
  facts, which is the revalidation
  [Program Hypergraph §5.1](https://clef-lang.com/spec/draft/program-hypergraph/#51-scoped-re-evaluation-and-witness-authorization)
  asks for.
- **Widths are derived, and arithmetic is exact.**
  [Width Inference](https://clef-lang.com/spec/draft/width-inference/) has no width-named type
  (§10, item 6), derives a width from a range (§3), and forbids defined wrapping as a stand-in for
  exact arithmetic (§7.1; §10, items 7 and 12). So contract arithmetic is exact, and
  [Width](Clef.RFC0004.Width.html) puts a fixed width only where the chapter puts one: at a
  declared boundary, where coverage is an obligation (`CCS8012`), and in a realization, whose
  capacity must cover every intermediate (§7.1). `byte_check_in_a_byte_never_fails` is §7.1's own
  example of two bytes and their sum.
- **Facts keep their provenance.** §2.1 asks a carried constraint to identify its originating guard
  and an interval consequence to keep its derivation provenance, and §2.3 asks a range derived for
  an application to keep its dependencies. `facts_have_origins` shows the elaborator's facts have
  origins local to the body, and `elaboration_reads_only_contracts` shows which declarations a
  stored result depends on. §2.3 also gives a shared formal the join of its call sites, which is
  the dependency on callers that `joined_width_moves_with_its_callers` prices. The sections of
  width inference cited here were read from the published draft on 2026-11-28, not at commit
  `0ad783d`.
- **Cost is informative.** [Conformance §8](https://clef-lang.com/spec/draft/conformance/#8-limits-of-conformance)
  requires no performance unless a requirement is stated as a cost bound. The ledgers of this RFC
  are design guidance, not conformance requirements.

## Drawbacks

1. **Annotations return.** The design documents moved away from `[<SMT Requires>]` attributes
   because of their burden. This RFC keeps inference for every rule the compiler knows, and asks
   for declarations only for intent, but intent still has to be written and maintained.
2. **A declared requirement can be wrong in either direction.** `declared_requirement_rejects_callers`
   shows one can refuse callers the body would serve, and fail to cover the body's own needs, which
   the body's own obligations then catch.
3. **Contracts become interface.** A caller's proof depends on the callee's `require` and `ensure`.
   Strengthening a `require` or weakening an `ensure` breaks callers, and stored evidence that used
   the old contract must be invalidated. `contract_edit_reaches_only_direct_callers` bounds that to
   the direct callers.
4. **Acceptance depends on the prover.** Under `Reject`, whether a program compiles depends on
   what the prover settles. `stronger_prover_emits_fewer_checks` also shows a stronger prover
   accepts everything a weaker one does, so a better compiler never refuses a program an older one
   accepted, but two implementations of different strength can disagree.
5. **Partial contracts are not lemmas.** A function used inside a contract needs `decreases`, or a
   contract could rest on a call that never returns (`partial_contract_as_fact_falsified`).
6. **The definedness rule refuses defined contracts.** `0 <= x && 10 / (x + 1) > 2` has a value in
   every state, and the syntactic rule refuses it (`syntactic_rule_is_incomplete`). Such a
   contract needs a prover for its definedness condition, or a rewrite.
7. **A check can need a wider register than the value it guards.** Under a loose `require`, the
   check before a write of `x + x` to a byte is computed in eleven bits
   (`checked_boundary_needs_eleven_bits`). Width inference already pays this for every
   intermediate, and a check is one more.
8. **Cheap widths need stated ranges.** A boundary write whose value no fact bounds is refused
   (`unbounded_boundary_write_refused`). A `require` written to bound it is one more declaration to
   maintain, and an edit to it re-elaborates every direct caller.

## Alternatives

| Alternative | Its cost against this RFC |
|---|---|
| Validation functions, left to the optimiser | A check per call inside a shared body (`validation_function_checks_every_call`), or a copy of the body per call site to remove it. Removal is an optimisation, not a guarantee |
| Inference only, no declarations | Intent such as `index < 5` cannot be inferred. An inferred requirement stored as a tree is exponential in branches |
| `[<SMT Requires("...")>]` attributes | The same semantics with the predicate in a string: no program-graph structure, so no sharing and no checked definedness. Quotations or keywords keep the structure |
| Run-time checks for every unsettled obligation | Conflicts with numeric selection §10.5.2. Costs a check per site where `Reject` costs none |
| Path-exact facts at every join | `2^k` environments after `k` branches |
| Unrolling loops to a fixed depth | Code linear in the depth, and no unbounded loop settled |
| Refinement or dependent types | The same obligations, moved into types. Heavier to write, and a separate RFC |
| Contracts read at the width of their values | `x < x + 1` is false at the top of every representation (`wrapping_contract_is_false`), proofs move from `QF_LIA` to `QF_BV`, and a stored verdict goes stale when a width changes (`wrapped_verdict_goes_stale`). Width inference §7.1 forbids it |
| A check computed in its operands' width | Saves the bits of the capacity, and loses the check: it never fails where the sum overflows (`byte_check_in_a_byte_never_fails`) |
| Parameter ranges from the join of call sites alone | No declaration to write, but one new caller re-sizes the shared body (`joined_width_moves_with_its_callers`), and a caller out of range is diagnosed in the callee's body rather than at its call |
| An undefined contract read as false, its definedness proved at each use | Accepts `require (10 / x > 2)` as `x <> 0 && 10 / x > 2`. Costs a definedness obligation at every use instead of one per contract, and under `Check` a test of the divisor inside the emitted check. Not modelled |

## Impact and migration

A program with no contracts is unchanged: the elaborator then settles only the obligations Clef
already derives. `assert` keeps its meaning. The new forms need reserved or contextual words, or a
spelling through quotations such as `require <@ index < 5 @>`, which needs no new keyword.

## Unresolved questions

1. **Spelling.** Keywords, contextual keywords, or quotations passed to intrinsics.
2. **Opting into a check.** Whether a contract can permit a check for its own `require`, such as
   `require P else trap`, and where its failure behaviour is defined, as §10.5.2 requires.
3. **The name of the always-active check**, given that `assert` is debug-only.
4. **`modifies`: declared or inferred.** Inferring it costs compiler work and storage per function.
   Declaring it costs the programmer and can be checked.
5. **Tiers.** Which discharge stages are Tier 1, which Tier 2, and what budget an obligation gets
   before it is reported as unresolved.
6. **Stored evidence.** [Incremental](Clef.RFC0004.Incremental.html) shows what a stored
   elaboration and a stored verdict depend on, and that a verdict used only where its premises are
   facts needs no invalidation. Open: how verdicts are keyed and kept on disk, whether premises are
   stored as written or as a fingerprint, how pending and refuted verdicts are kept, and how a
   store is pruned.
7. **`old E`** and postconditions over two states.
8. **Higher-order contracts in signatures.** How `map` states that it requires its argument's
   requirement at every element.
9. **Quantifiers and collection laws.** The syntax of `forall x in xs`, and which laws the standard
   library proves once and exports.
10. **Inferred postconditions.** Whether the compiler should infer `ensure` as well as `require`,
    and whether the storage that costs is worth it.
11. **The integers of a contract.** [Width](Clef.RFC0004.Width.html) answers the main question:
    contract arithmetic is exact, an erased contract costs no bits, and a `check` is computed in its
    capacity. Open: whether a check may be computed in a narrower representation where a proof
    shows wrapping cannot change its answer, which §7.1 allows for a modular realization whose
    equivalence to the source is established, and whether that proof is worth its compiler work.
12. **Ranges at a function boundary.** Whether a function without a `require` exports the join of
    its callers' ranges, as width inference §2.3 does today, or must be given a range at its
    declaration when it is compiled apart from its callers, as a library is.
*)
