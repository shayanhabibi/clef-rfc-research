(**md # RFC 0004: Erasable contracts and what they cost the compiler

| | |
|---|---|
| **Stage** | Draft |
| **Date** | 2026-11-28 |
| **Written against** | `clef-lang-spec` commit `26207e0` (2026-11-15) |
| **Assumes** | Nothing. The model is self-contained |
| **Process note** | Not yet submitted as a suggestion. It comes from a design conversation about inferred and declared proof requirements, and records which decisions in that design cost the compiler storage or instructions, and which save them. |

## Summary

Clef already derives proof obligations from the operations a program uses: an index must be in
bounds, a divisor must not be zero, a reference must outlive its use. This RFC adds a small set of
contract forms that the compiler recognises and that have no run-time form:

| Form | Meaning | Run-time form |
|---|---|---|
| `require P` | The caller must establish `P`; the body may assume it | None |
| `ensure P` | The body must establish `P` on return; the caller may assume it | None |
| `prove P` | The compiler must establish `P` here, from what it knows | None |
| `invariant P` | `P` holds before every iteration of a loop | None |
| `decreases E` | `E` falls at every recursive call, so the function terminates | None |
| `modifies x, y` | A call writes no variable but these | None |
| `check P` | Test `P` here and trap when it is false; keep `P` as a fact afterwards | One test, unless proved |

It then weighs each decision the design leaves open by what it costs or saves in four ledgers, and
proves each verdict in a model.

| Ledger | What is counted |
|---|---|
| Compiler instructions | The work of finding and settling obligations |
| Compiler storage | What the compiler keeps: facts, contracts, path environments |
| Emitted instructions | Checks a run of the program executes |
| Emitted storage | Checks and code the program contains |

## Motivation

The conversation began with this question: is a declared requirement cheaper than a validation
function, which has to run and cannot be erased even when the argument is a constant?

```fsharp
let getAt (v: Vector<5, int>) index =
    require (0 <= index && index < 5)
    v[index]

let getAtChecked (v: Vector<5, int>) index =
    if not (0 <= index && index < 5) then failwith "index"
    v[index]

getAt v 3          // 0 <= 3 && 3 < 5 is evaluated by the compiler: nothing runs
getAtChecked v 3   // the test is in the shared body, and runs on every call
```

The answer is yes, and the model says by how much. `declared_requirement_costs_nothing_at_a_constant_call`
and `validation_function_checks_every_call` in [Elaboration](Clef.RFC0004.Elaboration.html) prove
it for this pair. `elaborated_program_never_goes_wrong` and `elaboration_only_turns_wrong_into_trap`
prove it for every program: a requirement costs a check only where the compiler cannot settle it,
and nowhere else.

The same conversation went on to branches, collections, loops and recursion, and asked whether
contracts must be restricted. Each of those is a decision with a cost, and each has a module here.
Two later questions have modules of their own: what integers a contract is about when the program's
values have fixed widths, and what declared contracts do for incremental compilation and for the
provenance of facts.

## The decisions and their verdicts

Each row is a decision the design leaves open, the choice the proofs support, what that choice
saves and what it costs, against the alternative the
[Discussion](Clef.RFC0004.Discussion.html) lists for it.

| Decision | Choice | Saves | Costs | Proved in |
|---|---|---|---|---|
| A requirement as a contract, or as a validation function | `require` | A check on every call, or the copy of the body per call site that would remove it | One obligation per call, settled by evaluation when the argument is constant | [Elaboration](Clef.RFC0004.Elaboration.html) |
| A requirement inferred from the body, or declared | Infer what the language knows, declare intent | Inferred: refuses no caller the body could serve | Inferred as a tree: `2^k` nodes after `k` branches. As a shared graph: a constant per branch | [Inference](Clef.RFC0004.Inference.html) |
| A contract stored once, or the body reanalysed at each call | Store it | Compiler work, from the second call site on | Compiler work with a single call site, and one stored contract per function | [Inference](Clef.RFC0004.Inference.html) |
| The order of the discharge stages | Cheapest first | Compiler work, exactly when the cheap stage settles enough. Constants never reach a solver | Nothing: order never changes what is settled | [Discharge](Clef.RFC0004.Discharge.html) |
| The strength of the prover | As strong as the budget allows | Emitted checks and executed checks: never more of either | Compiler work | [Elaboration](Clef.RFC0004.Elaboration.html) |
| An obligation the prover cannot settle | Refuse, unless the contract allows a check | Refusing adds no check | Checking adds at most one check per site | [Elaboration](Clef.RFC0004.Elaboration.html) |
| A passed check kept as a fact | Keep it | Every later check of the same requirement | One stored fact | [Elaboration](Clef.RFC0004.Elaboration.html) |
| The join after a branch | One set of facts per program point | Storage: exact paths need `2^k` environments after `k` branches | An interval hull can lose a fact, and the check it would have settled | [Paths](Clef.RFC0004.Paths.html) |
| `require` inside a branch | Not allowed: use `prove` there | A guard settles a requirement with no check | Nothing | [Inference](Clef.RFC0004.Inference.html) |
| Facts about a collection | One quantified fact | Storage: one fact, against one per element and none that serves an unknown length. A check per element after `filter` | Nothing | [Collections](Clef.RFC0004.Collections.html) |
| A loop | `invariant` | Three obligations for any number of iterations, and no growth of the code | One stored expression | [Induction](Clef.RFC0004.Induction.html) |
| Recursion | The contract as its own hypothesis, and `decreases` where totality matters | One check of the body, whatever the depth | One stored measure | [Elaboration](Clef.RFC0004.Elaboration.html), [Induction](Clef.RFC0004.Induction.html) |
| What a contract may contain | Pure, and defined in every state, each part guarded by the ones before it | Erasure is sound, and the elaborator's total arithmetic is sound for what the program means | One pass over each contract where it is written, with no solver. Some defined contracts are refused, or need a prover | [Purity](Clef.RFC0004.Purity.html), [Definedness](Clef.RFC0004.Definedness.html) |
| A function used as a lemma | Total: `decreases` | A contract that cannot prove false | One stored measure, and its obligation | [Induction](Clef.RFC0004.Induction.html) |
| What a call may write | `modifies`, declared or inferred | The checks that forgotten facts would need | One list of variables per function, and a footprint test per fact | [Elaboration](Clef.RFC0004.Elaboration.html) |
| The integers of a contract | Exact, as in the platform-predicate fragment. A width belongs to a realization, not to a contract | An erased contract is never realized and costs no bits. Proofs stay in linear integer arithmetic, and stored verdicts survive a change of width | A check is computed in its capacity, the width of the hull of its intermediates, which can exceed the width of the value it guards | [Width](Clef.RFC0004.Width.html), [Incremental](Clef.RFC0004.Incremental.html) |
| A write to a declared representation | A requirement of coverage, settled by interval analysis over range facts | The check, wherever a `require` or a guard bounds the value. No solver | One pass over the value's expression. A refusal where no fact bounds it | [Width](Clef.RFC0004.Width.html) |
| The range of a parameter | Its `require`, where it has one, rather than the join of its call sites | The body's widths and stored evidence survive every change to its callers | A declaration, and one obligation at each call site | [Incremental](Clef.RFC0004.Incremental.html) |
| What a compiler keeps between compilations | Each function's elaboration, keyed by its declaration and its callees' contracts, and verdicts with their premises | An edit re-elaborates the edited function and at most its direct callers. A stored verdict is never wrong, only unused | One stored verdict per settled obligation, and a test of its premises at each use | [Incremental](Clef.RFC0004.Incremental.html) |

## What the proofs establish

| Point | Where |
|---|---|
| A requirement costs the emitted program a check only where the prover cannot settle it, and the result never goes wrong, through loops, calls and recursive calls | [Elaboration](Clef.RFC0004.Elaboration.html) |
| Inserting and removing checks changes no run except to trap where the source would go wrong | [Elaboration](Clef.RFC0004.Elaboration.html) |
| A stronger prover never costs emitted storage or emitted instructions | [Elaboration](Clef.RFC0004.Elaboration.html) |
| A constant argument is settled by evaluation, and a refuted requirement is a real error | [Discharge](Clef.RFC0004.Discharge.html) |
| The order of discharge stages changes cost, never strength | [Discharge](Clef.RFC0004.Discharge.html) |
| The inferred requirement is the weakest, and stored as a tree it is exponential in the branches | [Inference](Clef.RFC0004.Inference.html) |
| Exact joins cost an environment per path; the interval hull is the cheapest sound join and loses facts | [Paths](Clef.RFC0004.Paths.html) |
| A quantified fact replaces per-element facts and per-element checks | [Collections](Clef.RFC0004.Collections.html) |
| An invariant settles a loop that no unrolling settles; a measure makes a recursive contract total | [Induction](Clef.RFC0004.Induction.html) |
| Only pure, defined contracts may be erased | [Purity](Clef.RFC0004.Purity.html) |
| The elaborator, reasoning in total arithmetic, is sound for contracts that divide when every expression is defined, and is not sound without that rule | [Definedness](Clef.RFC0004.Definedness.html) |
| A partially correct contract used as a lemma can prove false | [Induction](Clef.RFC0004.Induction.html) |
| The width of a range is the least that holds it, and interval analysis is sound | [Width](Clef.RFC0004.Width.html) |
| A check computed in its capacity is exact; computed in its operands' width it can pass where its contract fails | [Width](Clef.RFC0004.Width.html) |
| A write to a declared representation is a requirement, settled with no check where a `require` bounds the value | [Width](Clef.RFC0004.Width.html) |
| Elaborating a function reads only its declaration and its callees' contracts, so an edit re-elaborates the function and at most its direct callers | [Incremental](Clef.RFC0004.Incremental.html) |
| Every fact traces to a node of the body or to a callee's `ensure`, at most three per node | [Incremental](Clef.RFC0004.Incremental.html) |
| Stored verdicts are sound in every later compilation, and survive a change of width because contract arithmetic is exact | [Incremental](Clef.RFC0004.Incremental.html) |

## How to read this RFC

| Module | Holds |
|---|---|
| [Language](Clef.RFC0004.Language.html) | The model: statements, contracts, and a semantics that counts executed checks |
| [Elaboration](Clef.RFC0004.Elaboration.html) | How obligations become nothing or a check, and the central theorems. The worked examples answer the conversation's first question |
| [Discharge](Clef.RFC0004.Discharge.html) | The cascade of discharge stages, constants, and the cost of stage order |
| [Inference](Clef.RFC0004.Inference.html) | Inferred requirements, what storing them costs, and declared requirements beside them |
| [Paths](Clef.RFC0004.Paths.html) | Branches and joins |
| [Collections](Clef.RFC0004.Collections.html) | Quantified facts, collection laws and higher-order contracts |
| [Induction](Clef.RFC0004.Induction.html) | Loop invariants, unrolling, recursion and termination |
| [Purity](Clef.RFC0004.Purity.html) | What may appear inside a contract |
| [Definedness](Clef.RFC0004.Definedness.html) | Contracts that divide: the partial reading, the rule that makes the elaborator sound for it, and how the rule is decided |
| [Width](Clef.RFC0004.Width.html) | Fixed-width integers: widths from ranges, the capacity of a check, and writes to declared representations as requirements |
| [Incremental](Clef.RFC0004.Incremental.html) | What an edit invalidates, where each fact comes from, and verdicts reused between compilations |
| [Discussion](Clef.RFC0004.Discussion.html) | What the proofs do not cover, how the design meets the specification, drawbacks, alternatives and open questions |

The research note
[Erasable contracts against the Clef sources](https://shayanhabibi.github.io/clef-rfc-research/research/contracts-and-proof-cost/)
records what the specification and the design documents already say about each idea.
*)
