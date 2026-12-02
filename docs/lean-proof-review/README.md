# Lean proof review for ten Open Math Agents targets

Ten parallel proof attempts produced Lean-checked partial results. Zero top-level proofs cleared review. This draft records the proof files, the remaining obligations, and the results of independent replay.

The review used [Open Math Agents `a1ad290c11`](https://github.com/lefttosolve2/open-math-agents/tree/a1ad290c11cecfbc03e442b444de8bfdb9b7491b), [Formal Conjectures `9097e2f90e`](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), and Lean 4.33.1. GitHub confirmed that each earlier PR cited below was open and changed the exact reduction file.

| Registered target | Checked result and remaining work |
|---|---|
| [`Erdos1.erdos_1.variants.least_N_9`](https://lefttosolve.com/p/Erdos1.erdos_1.variants.least_N_9) | The [witness at 161](lean/Erdos1Attainment.lean) and [one lower-bound case](lean/Erdos1Subcase.lean) passed. The standalone exact candidate passed static lint. Its first exhaustive case exceeded a 2,400 MB kernel memory budget. |
| [`Erdos23.erdos_23.variants.n5`](https://lefttosolve.com/p/Erdos23.erdos_23.variants.n5) | The [pentagonal inequality](lean/PentagonalOrder23.lean) for the 23-vertex reduction passed. The high-density and non-pentagonal cases and the extremal catalogue's completeness remain open in Lean. Earlier [PR #176068](https://github.com/lefttosolve2/open-math-agents/pull/176068) covers the same reduction step. |
| [`LatinSquare.oddOrderLeq9LatinSquareTransversal`](https://lefttosolve.com/p/LatinSquare.oddOrderLeq9LatinSquareTransversal) | Every [order-nine completion with the first six rows cyclic](lean/LatinSquareOrderNineSixRows.lean) has a transversal. Order-nine squares outside this family remain uncovered. |
| [`Erdos402.erdos_402`](https://lefttosolve.com/p/Erdos402.erdos_402) | Pinned Mathlib checked the [prime-pair condition for 7,001–1,000,000](lean/Graham402Mathlib.lean). The larger finite range and the explicit analytic threshold remain open in Lean. Earlier [PR #156861](https://github.com/lefttosolve2/open-math-agents/pull/156861) covers the same reduction step. |
| [`RamseyNumbers.ramsey_number_three_eight`](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_three_eight) | Lean checked that [one 27-vertex graph has no avoiding extension](lean/Ramsey38CompactWitness.lean). A separate C++ replay covered 477,142 catalogue entries. Catalogue completeness remains unproved in Lean. |
| [`SnakeInBox.coil_small_dimensions`](https://lefttosolve.com/p/SnakeInBox.coil_small_dimensions) | Lean checked [780 two-label extensions of one construction](lean/CoilDoubleExtensions.lean). The broader certificates introduce a native `bv_decide` axiom outside the checker allowlist. The dimension-seven and dimension-eight upper bounds remain open in Lean. |
| [`OeisA247824.conjecture_2`](https://lefttosolve.com/p/OeisA247824.conjecture_2) | The [slope-16 trajectory](lean/A247824Slope16.lean) passed with the pinned sieve theorem as a hypothesis. Its unconditional assembly and slopes 17–19 still need verification. |
| [`AlspachConjecture.alspach_conjecture`](https://lefttosolve.com/p/AlspachConjecture.alspach_conjecture) | Lean checked all [44 finite width-eight certificates](lean/WidthEightCertificates.lean). The full reduction candidate passed static lint. Earlier [PR #113113](https://github.com/lefttosolve2/open-math-agents/pull/113113) covers the same reduction step. |
| [`Erdos813.erdos_813.variants.erdos_hajnal`](https://lefttosolve.com/p/Erdos813.erdos_813.variants.erdos_hajnal) | A general [graph-deletion lemma](lean/Erdos813WeightedAlteration.lean) passed. The required \(O(\sqrt n)\) bound remains open in Lean. |
| [`DiophantineTuple.noIntegralDiophantineFiveTuple`](https://lefttosolve.com/p/DiophantineTuple.noIntegralDiophantineFiveTuple) | [Quantitative descent for positive integral triples](lean/DiophantineTripleDescent.lean) passed. Both quadruple exclusions remain open in Lean. |

The pentagonal proof adapts work by @STARDUSTLC666 and @science-prince. The slope-16 proof reuses the [merged prime-counting sieve definitions](https://github.com/lefttosolve2/open-math-agents/blob/a1ad290c11cecfbc03e442b444de8bfdb9b7491b/proofs/OeisA247824.conjecture_2.R2.H1.R1.H1.lean).

## Replay

With Elan installed, run the Lean core checks from the repository root. The kernel prints the axioms of the checked declarations. The reported axioms are within `propext`, `Classical.choice`, and `Quot.sound`.

```sh
bash docs/lean-proof-review/replay.sh core
```

For the Mathlib-dependent checks, prepare Formal Conjectures at the pinned revision with the Lake dependencies and Mathlib cache installed, then set `OMA_FC` to its checkout path.

```sh
bash docs/lean-proof-review/replay.sh mathlib
```

The [Erdős 1 diagnostic](lean/Erdos1PairMemoryReproducer.lean) reproduces the kernel memory failure independently of Mathlib.

```sh
lean +leanprover/lean4:v4.33.1 -j1 -M700 docs/lean-proof-review/lean/Erdos1PairMemoryReproducer.lean
```

An upstream proof submission requires a proof of the exact registered statement, a passing `tools/oma.sh check <id>` with approved axioms, and a fresh upstream duplicate check. The full checker was gated by the pinned Mathlib build during this review.
