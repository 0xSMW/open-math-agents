# Lean proof review for ten Open Math Agents targets

**Merge recommendation. Keep this draft open as a research handoff.** Both replay suites passed on Lean 4.33.1 with OMA-approved axioms. The branch adds about 4,750 lines of standalone review material and closes zero registered goals. Three reduction steps already have open PRs. The strongest reason to keep this draft is to give the next proof workers checked starting points and concrete failure cases.

The review used [Open Math Agents `a1ad290c11`](https://github.com/lefttosolve2/open-math-agents/tree/a1ad290c11cecfbc03e442b444de8bfdb9b7491b), [Formal Conjectures `9097e2f90e`](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), and Lean 4.33.1. GitHub confirmed that each earlier PR cited below was open and changed the exact reduction file.

## Erdős 1 · Nine distinct subset sums

Upstream already has the witness at 161. The useful addition is one checked lower-bound exclusion and a reproducible memory failure on the first of 153 top-pair cases. To finish, compose the existing reductions or split the exhaustive search into certificates Lean can replay for every candidate below 161. [Exclusion proof](lean/Erdos1Subcase.lean#L369)

## Erdős 23 · 25-vertex cut bound

The replay independently checks the five-fibre inequality covered by upstream PR #176068, giving reviewers a second implementation for that case. The root still needs the high-density cut bound, the non-pentagonal 23-vertex case, and completeness of the six extremal catalogue entries. [Arithmetic proof](lean/PentagonalOrder23.lean#L209) · [Earlier PR #176068](https://github.com/lefttosolve2/open-math-agents/pull/176068)

## Latin-square transversals

The checked cyclic-prefix family gives a concrete model for certifying order-nine completions from seven rows. To close the goal, extend coverage to both registered families of normalized seven-row prefixes and connect the certificates to the existing transversal reduction. [Checked family](lean/LatinSquareOrderNineSixRows.lean#L435)

## Erdős 402 · Graham gcd bound

The independent certificate covers the entire 7,001–1,000,000 reduction step. The 2,045-line certificate overlaps with open PR #156861, so its main value here is cross-checking. Finish the prime-pair coverage up to 2,220,000,000,000 and give an explicit analytic bound beyond that cutoff. [Mathlib proof](lean/Graham402Mathlib.lean#L9) · [Earlier PR #156861](https://github.com/lefttosolve2/open-math-agents/pull/156861)

## Ramsey R(3,8)

The reflection proof checks all avoiding extensions of one 27-vertex graph and can be reused to check more graphs. The external replay covered 477,142 catalogue entries. The upper bound needs Lean-certified coverage of every possible 27-vertex restriction and extension checks for all representatives. [Reflection proof](lean/Ramsey38CompactWitness.lean#L111)

## Hypercube coils

The checked 780 two-label extensions give a test set for a finite checker. The broader bit-vector experiments introduced a native axiom outside OMA’s allowlist. To finish the upper bounds of 48 and 96, prove that the search covers all relevant parity masks and connect its kernel-checked obstructions to the induced-cycle definition. [Two-label check](lean/CoilDoubleExtensions.lean#L65)

## OEIS A247824

The slope-16 trace checks 184 transitions with the existing sieve correctness theorem as a hypothesis. It gives one worked example of the forward-bound method. To finish, discharge that hypothesis in the registered proof, certify the remaining forward and backward bounds, and finish the large indexed-prime witness and remaining rank exclusions. [Slope-16 proof](lean/A247824Slope16.lean#L121)

## Alspach cycle decompositions

All 44 finite width-eight plans passed replay and matched the local reduction candidate, independently checking the input for the step covered by PR #113113. Finish by validating the Langford extension in the exact leaf and closing the other outstanding leaves on that reduction route. [Finite certificates](lean/WidthEightCertificates.lean#L346) · [Earlier PR #113113](https://github.com/lefttosolve2/open-math-agents/pull/113113)

## Erdős 813 · Erdős–Hajnal bound

The graph-deletion lemma is a checked ingredient, and the lower bound is already merged upstream. The proposed application gives only an $O(n^{6/11}\log n)$ bound on paper. The proof needs a construction or stronger alteration estimate that controls the forbidden configurations and attains $O(\sqrt n)$. [Deletion lemma](lean/Erdos813WeightedAlteration.lean#L276)

## Integral Diophantine quintuples

The descent to Euler triples is a checked structural lemma. Its statement does not carry a hypothetical fourth or fifth element along the descent. Finish by formalizing Fujita’s regularity theorem for a hypothetical quintuple and He–Togbé–Ziegler’s Pell and logarithmic bounds excluding extension in the regular case. [Descent proof](lean/DiophantineTripleDescent.lean#L240)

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
