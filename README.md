# Removable singularities for anisotropic minimal surfaces

A properly embedded stationary surface in a punctured three-dimensional region can accumulate at the missing point. When does its closure pass through that point as a single regular surface? This Lean 4 project treats the two criteria in *Removable Singularities for Anisotropic Minimal Surfaces* by Antonio De Rosa, Aria Halavati and Ling Wang.

**Both proofs are conditional.** They establish implications from nine distinct classical results supplied as explicit arguments. Three are common to both proofs. The project does not prove these nine results. See [Classical inputs](docs/CLASSICAL-INPUTS.md) for their statements, sources and uses.

| Paper | Lean declaration | Local hypothesis near the puncture | Classical arguments |
|---|---|---|---|
| Theorem 1.1 | [`RemovableSingularityLean.main`](RemovableSingularityLean/StableTheorem.lean) | Stability | Three disk results and two planar Harnack estimates |
| Theorem 1.2 | [`RemovableSingularityLean.topthm`](RemovableSingularityLean/MainTheorems.lean) | Finite sum of genera, uniformly over finite disjoint families | The same three disk results and four results on curves and surfaces |

In both cases the relative closure is embedded and stationary. One graph on one disk describes the entire surface near the point. Its second derivatives are Hölder continuous for **every** exponent strictly between zero and one. The disk is fixed before choosing the exponent. Theorem 1.1 also extends stability on each open subset where it holds off the puncture.

The ambient metric is C⁴. The integrand on normals is C³ away from zero and satisfies the global H1–H3 bounds. The surface may be disconnected. Neither statement assumes a global orientation, a finite number of ends, finite area or finite total curvature.

The revised manuscript follows the two removal arguments. The introduction states the hypotheses and the common graph conclusion. Section 2 gives the norm and flow conventions. The proof of Theorem 1.2 in Section 3 explains the genus comparison. The [statement comparison](docs/STATEMENTS.md) separates these interpretations from the formal implications. Section 8 on applications lies outside the formalization.

## Reading the proofs

Start with the complete declarations linked above. Each file ends with an application of the corresponding extension theorem. The [statement comparison](docs/STATEMENTS.md) explains the geometric definitions, quantifiers and parts of the comparison that use written mathematics. The [proof guide](docs/PROOF-DEPENDENCIES.md) follows the two arguments to their common local removal step.

- [Foundations](RemovableSingularityLean/Foundations) defines the integrand, surface, variations and genus.
- [Removal criteria](RemovableSingularityLean/RemovalCriteria) and [local geometry](RemovableSingularityLean/LocalGeometry) supply the common analysis.
- [Finite genus](RemovableSingularityLean/FiniteGenus) contains the topological argument for Theorem 1.2.
- [One-sided curvature](RemovableSingularityLean/OneSidedCurvature), [intrinsic flux](RemovableSingularityLean/IntrinsicFlux), [ordered lines](RemovableSingularityLean/OrderedLine), [weights](RemovableSingularityLean/Weights) and [stable removal](RemovableSingularityLean/StableRemoval) develop the stability argument.

## Reproduce the checks

The fresh Windows build, checks of both theorem types, dependency and axiom checks and project kernel replay passed for the sources in version 1.0.0. The [verification report](docs/VERIFICATION.md) gives the results and their limits.

Use Git, Lean with Lake through elan, and Python 3.11 or later. In a fresh checkout, populate the Mathlib cache, build the library and run the verifier. An existing complete cache at the manifest revisions can be reused.

```sh
lake exe cache get
lake build --wfail
python scripts/verify.py
```

[Lean 4.36.0](lean-toolchain) and [Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](lake-manifest.json) are pinned. The [library root](RemovableSingularityLean.lean) imports all 3,255 other project modules. The verifier checks the two full signatures, examines the compiled dependencies and replays project declarations with Lean's own kernel. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. An axiom check cannot discharge the explicit classical arguments.

## Errata and deviations

The [historical comparison and revision guide](docs/ERRATA-AND-DEVIATIONS.md) records **0 confirmed errata and 13 grouped deviations** against the original source. These are grouped by topic. The linked guide explains which differences the revised text addresses. The applications, parts of the comparison of conventions and the full generality of some auxiliary estimates involve additional written arguments. The revised manuscript omits the separate dilation criterion of the original draft.

## Citation and license

Please cite Antonio De Rosa, Aria Halavati and Ling Wang, *Removable Singularities for Anisotropic Minimal Surfaces: Lean Formalization*, version 1.0.0. See the [citation metadata](CITATION.cff) and [release notes](RELEASE-NOTES.md). The [file manifest](SHA256SUMS) lists the SHA-256 digest of every distributed file except the manifest itself.

The project’s Lean sources, verification tools and original software documentation are licensed under the [Apache License 2.0](LICENSE). The license does not extend to the paper, its illustrations or third-party materials. The repository contains neither the manuscript nor the dependency sources.
