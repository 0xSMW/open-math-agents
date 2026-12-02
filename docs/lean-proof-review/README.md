# Lean proof review for ten Open Math Agents targets

**Merge recommendation. Keep this draft open as a research handoff.** The follow-up adds reusable certificate checkers for Erdős 1 and order-nine Latin transversals. Both top-level proofs remain open. Three reduction steps from the initial round already have open upstream PRs.

The review used [Open Math Agents `a1ad290c11`](https://github.com/lefttosolve2/open-math-agents/tree/a1ad290c11cecfbc03e442b444de8bfdb9b7491b), [Formal Conjectures `9097e2f90e`](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), and Lean 4.33.1. GitHub confirmed that each earlier PR cited below was open and changed the exact reduction file.

## Erdős 1 · Nine distinct subset sums

Lean checked that a nine-element set with distinct subset sums needs a maximum of at least 150. The generator splits the searches at maxima 148 and 149 into bounded checks. Lean verifies the rank constraints, the coverage of the split, and each exclusion. This independently replays part of the range already covered by upstream proof files. The reusable search is the contribution. [Lower-bound theorem](followup/erdos1/Ladder150.lean#L6) · [Generator](followup/erdos1/search.py)

The three-window rank argument excludes every candidate with second-largest element 142 or 143, largest at most 160, and third-largest at most 141. For second-largest element 143, only third-largest value 142 remains. [High-range exclusion](followup/erdos1/Profile141.lean#L104)

The published witness gives an upper bound of 161. The focused lower-bound assembly still needs maxima 150–160. The pinned upstream middle-range reduction already has proof files through 151, so the unfilled high-range reduction starts at 152. The focused rank certificate uses data from that upstream work. [Rank source](https://github.com/lefttosolve2/open-math-agents/blob/a1ad290c11cecfbc03e442b444de8bfdb9b7491b/proofs/Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H1.lean)

## Erdős 23 · 25-vertex cut bound

The replay independently checks the five-fibre inequality covered by upstream PR #176068, giving reviewers a second implementation for that case. The root still needs the high-density cut bound, the non-pentagonal 23-vertex case, and completeness of the six extremal catalogue entries. [Arithmetic proof](lean/PentagonalOrder23.lean#L209) · [Earlier PR #176068](https://github.com/lefttosolve2/open-math-agents/pull/176068)

## Latin-square transversals

Lean verified the registered no-coloring conclusion for 1,933 distinct normalized seven-row prefixes. The count combines 131 prefixes across all eight canonical second rows and 1,816 prefixes with five fixed rows in the marked `(3,3,3)` family, with 14 overlaps. The checker proves that an impossible coloring has a finite, Boolean-checkable odd closed walk. [Registered conclusions](followup/latin/LatinSquareOrderNineResults.lean) · [Certificate equivalence](followup/latin/LatinSquareOrderNineTranscript.lean#L83)

Both full registered branches still need coverage for the other choices of the fixed rows. The checked equivalence supports searches that use multiple partial-transversal steps, and Python emits proof data that Lean checks. [Signed search](followup/latin/latin_signed_search.py)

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

Run the follow-up checks with Python 3 and the same pinned checkout. The runner generates the search tables in a temporary directory and checks them a module at a time.

```sh
bash docs/lean-proof-review/replay-focused.sh erdos1
bash docs/lean-proof-review/replay-focused.sh latin
```

The [Erdős 1 diagnostic](lean/Erdos1PairMemoryReproducer.lean) reproduces the kernel memory failure independently of Mathlib.

```sh
lean +leanprover/lean4:v4.33.1 -j1 -M700 docs/lean-proof-review/lean/Erdos1PairMemoryReproducer.lean
```

An upstream proof submission requires a proof of the exact registered statement, a passing `tools/oma.sh check <id>` with approved axioms, and a fresh upstream duplicate check. The full checker was gated by the pinned Mathlib build during this review.
