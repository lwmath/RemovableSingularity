# Statement comparison

The source is Antonio De Rosa, Aria Halavati and Ling Wang, *Removable Singularities for Anisotropic Minimal Surfaces*, Theorems 1.1 and 1.2 and the following regularity convention. The TeX of the revised paper has SHA-256 `32ad2c0a3ddcb094079d00997fdd96070c560b410cd85b29976eabf9841f0989`. The original comparison used SHA-256 `ac2e8fddf39ab60e07ea9cdaaf07ad755aff4ff20e01106df04958878b152c9d`. The manuscript is not bundled.

| Source | Complete command in namespace `RemovableSingularityLean` | SHA-256 of the command |
|---|---|---|
| Theorem 1.1 | [`main`](../RemovableSingularityLean/StableTheorem.lean) | `21831fd359eddbd9d2e0d934a7e0db980caeb2aebdb7adfcf45dd4e5a712be7d` |
| Theorem 1.2 | [`topthm`](../RemovableSingularityLean/MainTheorems.lean) | `e4598b6084aa7a80300e4c38ffbe84d1a9a343c2e6cb3eae9bcf559dc9eb38f7` |

The hash begins at `theorem` and includes the proof and one final LF in UTF-8. Both commands have the approved conditional form. [Consumer](../scripts/Consumer.lean.in) imports only the library root and applies the two constants at independently specified full types. [Classical inputs](CLASSICAL-INPUTS.md) identifies every extra proposition.

## Ambient space and integrand

The ambient space is a smooth second-countable three-manifold with a C⁴ Riemannian metric. The extended metric and Borel data implement distance and integration. There is no completeness requirement.

For a nonzero vector, multiply the plane density on its orthogonal complement by its length. At zero set the result to zero. This gives the absolutely homogeneous normal representation `G`. Conversely either unit normal gives the same unoriented plane density. The [slope atlas](../RemovableSingularityLean/Foundations/SlopeAtlas.lean) and [plane projection](../RemovableSingularityLean/Foundations/PlaneProjection.lean) compare local descriptions. The [integrand predicate](../RemovableSingularityLean/Foundations/Integrand.lean) requires joint C³ regularity away from zero.

One constant $0\lt\lambda\le 1$ works throughout the manifold. For unit normals, H1 bounds the value between $\lambda$ and $1/\lambda$. H2 bounds the sum of nine multilinear operator norms by $1/\lambda$. The ordered derivatives are H, V, HH, HV, VV, HHH, HHV, HVV and VVV, with the outer derivative written first. Independent unit slots for the nine terms allow their suprema to be taken separately. H3 bounds the vertical Hessian below by $\lambda$ times the squared length on the normal's orthogonal complement. No Hölder modulus for third derivatives is assumed.

With Hilbert norms in orthonormal frames, a bound on the sum implies the operator norm bound with the same constant. In the reverse direction each tensor of order at most three has at most 27 components bounded by its operator norm. Thus $\lambda/\sqrt{27}$ works simultaneously for the three bounds. See [tensor estimates](../RemovableSingularityLean/Foundations/TensorBounds.lean).

The abstract summarizes the local removal result. On a relatively compact neighborhood of the puncture, continuity, positivity and ellipticity on the compact unit bundle over its closure provide a common constant. The formal statements retain the global bounds above on their chosen ambient manifold.

## Surface and variations

Let U be open and let p belong to U. The [surface and variation predicates](../RemovableSingularityLean/Foundations/Variation.lean) give a locally regular C² zero set S without boundary, contained and relatively closed in U ∖ {p}, with p in its closure. Stationarity holds throughout U ∖ {p}.

The tests quantify over C¹ ambient vector fields and relatively compact open windows containing the support, with closure in the test region. A common time interval carries integral curves through every point. The energy of the deformed surface in the window has derivative zero at time zero for stationarity. Stability requires an actual first derivative near zero whose derivative at zero exists and is nonnegative. See [window integrability](../RemovableSingularityLean/RemovalCriteria/PlaneWindow.lean) and [stability for plane energy](../RemovableSingularityLean/StableRemoval/PlaneStability.lean). Properness gives local control away from the puncture. No finite-area assumption is made near it.

## The two hypotheses

Both statements ask for some open neighborhood W of p contained in U.

- **Theorem 1.1** assumes stability in W ∖ {p}.
- **Theorem 1.2** assumes [finite genus](../RemovableSingularityLean/Foundations/Genus.lean) for S restricted to W ∖ {p}. One natural number bounds the sum over every finite pairwise disjoint family of compact connected subsurfaces, including families meeting different components. Each summand counts a system of disjoint embedded open annuli whose cores have connected complement in that subsurface. The bound ranges over all such systems. There is no assumption of connectedness, global orientability, stability or a bound on ends.

The comparison between cut counts and ordinary orientable genus and the passage between smooth and topological subsurfaces use written mathematics. The [local two-sidedness theorem](../RemovableSingularityLean/LocalGeometry/TSTwoSided.lean) has a separate Lean proof. See [the scope of the identifications](ERRATA-AND-DEVIATIONS.md) before interpreting the statements in the language of the paper.

## The common conclusion and the stability clause

The relative closure of S in U is embedded and stationary in U. In the chart at p its entire intersection with one open neighborhood is a graph over an open Euclidean disk of positive radius. The linear inclusion is isometric, the normal is perpendicular and has length one, and the graph height vanishes at the center. The image equality rules out additional sheets in that neighborhood.

The disk, frame, normal and graph function are chosen **before** the exponent. The function is C² on the disk. For each $0\lt\gamma\lt1$ one nonnegative constant controls the Hölder difference of its second derivative on every pair of points there. Only the constant may depend on the exponent.

Theorem 1.1 further quantifies over **every** open V contained in U. If S is stable on V ∖ {p}, its relative closure is stable on V. There is no requirement that V lie in W or contain p.

## Reading the revision

The introduction fixes the global hypotheses and the sum of operator norms. The graph statement following Theorem 1.2 applies to **both** conclusions. Section 2 specifies the flow tests, area normalization, comparison of tensor norms and local choice of side. The proof of Theorem 1.2 in Section 3 explains the cut count and the use of topological subsurfaces. These changes make the mathematical interpretations explicit. Neither theorem command nor its types have changed. The statements make no assertion about the min–max applications.
