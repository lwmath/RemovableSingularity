# Proof guide and dependency checks

## The two routes

The [stable theorem](../RemovableSingularityLean/StableTheorem.lean) applies [`stable_extension`](../RemovableSingularityLean/StableRemoval/StableExtension.lean). The alternative in the chart either supplies the extension or produces a sequence on which to test stability. The one-sided curvature bound uses both planar Harnack estimates. The intrinsic flux argument controls changes of weights along distance levels, including the contributions from the interface. In the weight construction the [ordered-line operator](../RemovableSingularityLean/Weights/BandLineOperator.lean) uses `exists_line_scales`. [`radial_last_selected`](../RemovableSingularityLean/StableRemoval/RadialLastSelected.lean) combines the [test estimates](../RemovableSingularityLean/Weights/BandMomentTests.lean) with [`band_moment_selected`](../RemovableSingularityLean/Weights/BandMomentSelected.lean). The latter applies [moment induction](../RemovableSingularityLean/Weights/BandMomentInduction.lean) with the supplied estimates. The resulting bounds on the [selected sequence](../RemovableSingularityLean/StableRemoval/RadialLastSequence.lean) yield the contradiction.

The [finite-genus theorem](../RemovableSingularityLean/MainTheorems.lean) applies [`finite_genus_extension`](../RemovableSingularityLean/FiniteGenus/Extension.lean). The [level bands](../RemovableSingularityLean/FiniteGenus/LevelBands.lean), [Euler bound](../RemovableSingularityLean/FiniteGenus/CutClassification.lean) and [index count](../RemovableSingularityLean/FiniteGenus/SignedCount.lean) use the four topology inputs. The radial minima argument with a family of comparison disks gives the graph and stationarity in a chart. The final change of scale returns the graph on a disk in the original coordinates.

Both proofs use the local comparison construction. The three disk arguments supply solvability, boundary extension and regularity for this construction. The [classical input register](CLASSICAL-INPUTS.md) records the mathematical content of each argument. The [deviations](ERRATA-AND-DEVIATIONS.md) distinguish the estimates needed here from more general auxiliary statements.

## Reading the compiled graph

Each entry in the middle columns counts distinct declarations carrying that input directly as a binder in the corresponding proof closure. A declaration occurring in both closures counts in both columns. The final column locates the terminal uses by following proof references between declarations carrying the same input.

| Input | Theorem 1.1 | Theorem 1.2 | Terminal uses |
|---|---:|---:|---|
| DIR-L4 | 11 | 14 | `comparison_correction` |
| EXT-D2 | 7 | 8 | `comparison_from_circle` |
| SCH-D2 | 8 | 10 | `comparison_classical` |
| HN-D2 | 66 | 0 | `tube_fixed_chain`, `tube_wall_compare` |
| WH-D2 | 63 | 0 | `tube_wall_chain` |
| TOP-C1 | 0 | 5 | `interior_level_bands` |
| BC-S2 | 0 | 5 | `interior_level_bands` |
| CL-S2 | 0 | 7 | `superlevel_euler_bound` |
| PH-S2 | 0 | 6 | `positive_critical_count` |

The [graph probe](../scripts/Graph.lean.in) reads project constants from types, bodies including opaque proofs, and inductive constructor lists. It records direct binders of the nine proposition types and checks whether each bound variable occurs in the rest of the term. The [verifier](../scripts/verify.py) checks the two providers and terminal uses and writes the two sorted name sets. Occurrence alone does not establish mathematical necessity. The proofs may also depend on upstream declarations.

| Project closure | Names | Owning modules |
|---|---:|---:|
| Theorem 1.1 | 9,529 | 2,872 |
| Theorem 1.2 | 2,301 | 361 |
| Union | 10,272 | 2,985 |

A module import can provide notation, instances, simplification rules or additional theorems. This explains why the full import list is longer than either proof closure. A [separate traversal](../scripts/FullClosure.lean.in) follows upstream constants as well and checks the axioms for each theorem and for all project names.

## Reading in paper order

| Part | Key dependency |
|---|---|
| Sections 2–3 | Use the graph estimates and disk family for removal. A regular-level count and the two tangency directions give the finite-genus route to finite curvature. Zero area growth exponent gives a separate route under stability. |
| Sections 4–5 | Control the bad set by the one-sided estimate. Terminal contributions in the intrinsic flux come from two arrivals, possibly from one center. |
| Appendix A and Section 6 | Use the atomic interior and edge bounds and finite perturbations on parallel lines before transferring the estimates to sheets and integrating over cubes. |
| Sections 6–7 | The inverse-radius estimate is proved by induction with the earlier moments available. The final radial test uses the resulting uniform bound. The lower bound and the one-sided upper bound concern the same signed pairing. |

This table groups arguments by their use. For example, the general integral estimate in the appendix and the summary lemmas grouping the line estimates are not required as such by the compiled proof. The actual calls are described in [the comparison](ERRATA-AND-DEVIATIONS.md).
