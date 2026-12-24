# Classical inputs

[Theorem 1.1 (`main`)](../RemovableSingularityLean/StableTheorem.lean) takes five additional premises.
[Theorem 1.2 (`topthm`)](../RemovableSingularityLean/MainTheorems.lean) takes seven.
The first three are common to both. The library defines all nine propositions and proves the removal theorems **conditional on the indicated arguments**. It supplies no Lean proofs of these propositions. The references and reductions below explain their mathematical basis. An axiom report does not list hypotheses passed as arguments.

| Theorem | Reference | Argument and definition | Where the proof applies it |
|---|---|---|---|
| Both | DIR-L4 v1 | [`hdir : diskDirichletL4`](../RemovableSingularityLean/RemovalCriteria/ComparisonDirichlet.lean) | [`comparison_correction`](../RemovableSingularityLean/RemovalCriteria/ComparisonCorrection.lean) |
| Both | EXT-D2 v1 | [`hext : diskExtension`](../RemovableSingularityLean/RemovalCriteria/ComparisonSchauder.lean) | [`comparison_from_circle`](../RemovableSingularityLean/RemovalCriteria/ComparisonFromCircle.lean) |
| Both | SCH-D2 v1 | [`hsch : diskSchauder`](../RemovableSingularityLean/RemovalCriteria/ComparisonSchauder.lean) | [`comparison_classical`](../RemovableSingularityLean/RemovalCriteria/ComparisonClassical.lean) |
| 1.1 | HN-D2 v1 | [`hN : planarFluxHarnack`](../RemovableSingularityLean/OneSidedCurvature/TubeWallHarnack.lean) | [`tube_wall_compare`](../RemovableSingularityLean/OneSidedCurvature/TubeWallCompare.lean) and [`tube_fixed_chain`](../RemovableSingularityLean/OneSidedCurvature/TubeFixedChain.lean) |
| 1.1 | WH-D2 v1 | [`hW : planarFluxWeakHarnack`](../RemovableSingularityLean/OneSidedCurvature/TubeWallWeak.lean) | [`tube_wall_chain`](../RemovableSingularityLean/OneSidedCurvature/TubeWallChain.lean) |
| 1.2 | TOP-C1 v2 | [`hcircle : compact_curve_formula`](../RemovableSingularityLean/FiniteGenus/LevelBands.lean) | [`interior_level_bands`](../RemovableSingularityLean/FiniteGenus/LevelBands.lean) |
| 1.2 | BC-S2 v1 | [`hcollar : signed_bicollar`](../RemovableSingularityLean/FiniteGenus/LevelBands.lean) | [`interior_level_bands`](../RemovableSingularityLean/FiniteGenus/LevelBands.lean) |
| 1.2 | CL-S2 v1 | [`hclass : compact_surface_formula`](../RemovableSingularityLean/FiniteGenus/CutClassification.lean) | [`superlevel_euler_bound`](../RemovableSingularityLean/FiniteGenus/CutClassification.lean) |
| 1.2 | PH-S2 v1 | [`hph : outward_index_formula`](../RemovableSingularityLean/FiniteGenus/SignedCount.lean) | [`positive_critical_count`, the local lemma used by `signed_critical_count`](../RemovableSingularityLean/FiniteGenus/SignedCount.lean) |

## Comparison disks

Write $B$ for the open unit disk in the plane and $K$ for its closure.
[`diskJet`](../RemovableSingularityLean/RemovalCriteria/ComparisonDirichlet.lean) consists of continuous $u,g$ on $K$ and four $L^4$ entries $W_{jk}$, with $g=\nabla u$ in $B$ and $W_{jk}=\partial_j g_k$ in distributions there. The measure on $K$ comes from Lebesgue measure restricted to $B$. Traces use continuous representatives. For continuous circular data $a$, the angular bound $\eta$ means that $b(t)=a(e^{it})$ is $C^2$ and that $`\|b\|_\infty,\|b'\|_\infty,\|b''\|_\infty,[b'']_{1/4}`$ are each at most $\eta$.

GT denotes D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, second edition, 2001 reprint.

### 1. Constant coefficient Dirichlet problem

For each real symmetric $2\times2$ matrix $D\geq \ell I$ with $\ell\gt0$, there are bounded linear maps $U,V,H_{jk}$ from $L^4(B)$ to the respective jet spaces and a constant $C\geq0$. For every $x\in L^4(B)$ they give a jet with zero trace for $Ux$,
$\sum_{j,k}D_{jk}H_{jk}x=x$ in $L^4$, and $`[Vx]_{1/2}\leq C\|x\|_4`$ on $K$.

[GT, Theorem 9.15 and Lemma 9.17](https://doi.org/10.1007/978-3-642-61798-0_9) give unique solvability and the $W^{2,4}$ bound. [Theorem 7.26(ii)](https://doi.org/10.1007/978-3-642-61798-0_7) gives the $C^{1,1/2}$ representative and pointwise zero trace. The correction uses the symmetric elliptic matrix obtained by freezing the coefficients. The constant may depend on that matrix.

### 2. Extension from the circle

For every $\delta\gt0$ there is $\eta\gt0$ such that every datum with angular bound $\eta$ extends to a jet with $`\|u\|_\infty,\|g\|_\infty,\max_{jk}\|W_{jk}\|_4`$ all strictly below $\delta$ and $`[g]_{1/2}\leq1`$.

Multiply the angular datum by a smooth radial cutoff equal to zero near the center and one near the rim, as in [GT, Lemma 6.38, Remark 2](https://doi.org/10.1007/978-3-642-61798-0_6). Angular charts on the fixed annulus give a $C^{2,1/4}$ bound by a constant times $\eta$. This supplies small initial data for the comparison problem while preserving the prescribed trace.

### 3. Schauder estimate for a strong solution

For $\ell,M\gt0$ choose $C\gt0$ before $\varepsilon\gt0$. On $K$ let $A\geq\ell I$ be symmetric. Each entry has supremum and half-Hölder seminorm at most $M$, and $f$ has both bounds at most $\varepsilon$. Suppose a jet satisfies $\sum_{jk}A_{jk}W_{jk}=f$ almost everywhere, $u=a+t$ on the rim for a constant $t$ and angular bound $\varepsilon$, and $|u-t|\leq\varepsilon$ on $K$. Then $u$ is $C^2$ in $B$, the equation holds pointwise there and $`\|D^2u\|\leq C\varepsilon`$.

Subtract $t$, use the angular lift above and lower the Hölder exponent of $A,f$ to $1/4$. [GT, Theorems 6.14 and 6.6](https://doi.org/10.1007/978-3-642-61798-0_6) give a classical solution and its estimate. The difference from the shifted strong solution belongs to $W^{1,4}_0$ by [§7.5](https://doi.org/10.1007/978-3-642-61798-0_7), so [Theorem 9.15](https://doi.org/10.1007/978-3-642-61798-0_9) identifies the two solutions. In the application the comparison equation has ellipticity bound $\ell/48$, and both the supremum and the Hölder seminorm of exponent $1/2$ of the forcing are bounded by $M|h|$ at scale $h$.

## Positive planar functions in the stable case

Let $g$ be a scalar function strictly positive on the indicated closed ball, $z$ the Riesz vector of a covector field $X$, and $v=\nabla g$. Both $g$ and $X$ are $C^1$ at every point of the indicated closed ball. There they satisfy

$$
|z|\leq K(g+|v|),\qquad
\lambda |v|^2\leq z\cdot v+Kg|v|.
$$

### 4. Harnack comparison

For $\lambda,K\gt0$ a single $C\geq1$ works for all centers $p$ and $0\lt r\leq1$. On the closed $4r$-ball about $p$ also assume $`|\mathrm{div}\,z|\leq K(g+|v|)`$. Then $C^{-1}g(p)\leq g(y)\leq Cg(p)$ for $y\in B_r(p)$.

To apply [GT, Theorem 8.20](https://doi.org/10.1007/978-3-642-61798-0_8), write $z=Av+bg$. Where $|v|\geq\max(1,2K/\lambda)g$, take $e=v/|v|$, $w=z/|v|$, $b=0$ and $A=(w\cdot e)I+w\otimes e-e\otimes w$. Elsewhere take $A=\lambda I$ and $b=(z-\lambda v)/g$. The coefficients are bounded in terms of $\lambda,K$ and the ellipticity bound is $\lambda/2$. With $`(c,d)=-(\mathrm{div}\,z)(v,g)/(|v|^2+g^2)`$, the equation is $\mathrm{div}(A\nabla g+bg)+c\cdot\nabla g+dg=0$. Apply the theorem at radii strictly between $|y-p|$ and $r$. The lower order bounds after scaling are uniform since $r\leq1$.

The [flux calculation](../RemovableSingularityLean/OneSidedCurvature/TubeWallSystem.lean) for two stationary graphs gives $\lambda=\ell/27$ and $K=3L$. A second application chains 128 comparisons at radius $1/128$.

### 5. Weak Harnack estimate

Fix $\lambda,K,R\gt0$ and an integer $q\geq1$ before choosing $C\geq1$. On the closed $5R$-ball about any $p$, assume only the upper bound $`\mathrm{div}\,z\leq K(g+|v|)`$ on the divergence. For any $s,b\gt0$ and any $B_s(a)\subseteq B_{2R}(p)$ on which $g^q\geq b$, one has $s^2b\leq Cg(y)^q$ throughout $B_R(p)$.

In the preceding construction replace the divergence in $(c,d)$ by its positive part. The resulting operator applied to $g$ is nonpositive. [GT, Theorem 8.18, (8.47) and (8.54)–(8.59)](https://doi.org/10.1007/978-3-642-61798-0_8) allows every finite such moment in dimension two. The integral of $g^q$ over $B_{2R}(p)$ lies between $\pi s^2 b$ and $C_{\mathrm{GT}}^qR^2g(y)^q$. The proof uses this estimate on individual disks in the chain.

## Topology in the finite-genus case

### 6. Compact curves

Every nonempty compact connected Hausdorff space charted on the real line is homeomorphic to the unit circle by [Frolík, §1, Theorem 1](https://dml.cz/bitstream/handle/10338.dmlcz/142137/ActaCarolinae_003-1962-1_1.pdf#page=2). The proof applies this to each component of the compact part of a regular level disjoint from the outer rim. Components are open by local connectedness and closed by connectedness of their closures.

### 7. A collar on both sides

Let $C$ be compact in an open subset $V$ of a metric space $X$. Around each point of $C$ suppose there is a planar chart whose first coordinate equals the same function $f:X\to\mathbb R$ and whose zero slice is precisely $C$ in that chart. Then $C\times(-1,1)$ embeds openly in $X$ with image in $V$, fixing $`C\times\{0\}`$ pointwise.

On the union of the charts inside $V$, the two closed sign regions share $C$. Chart rectangles give local collars on each side. Apply [Brown, Theorem 1](https://www.maths.gla.ac.uk/~mpowell/Brown%20collars.pdf#page=8) to each side and glue the collars and their inverses along $C$. The image is relatively open on both sides, hence open. The [level construction](../RemovableSingularityLean/FiniteGenus/LevelAnnuli.lean) uses $f=u-t$. Restricting one embedding to the components gives disjoint annuli. Only the middle slice is prescribed, and the empty level is allowed.

### 8. Compact surface formula

Let $D\subseteq\mathbb R^3$ be compact with a half-plane atlas identifying the zero face in every chart with the intrinsic boundary $B\subseteq D$. For any finite enumeration of the components $D_j$ there are nonnegative integers $k_j,r_j$, with $r_j\leq2$, such that

$$
\chi(D)=\sum_j(2-r_j-2k_j)-|\pi_0(B)|.
$$

Each $D_j$ must admit $k_j$ disjoint open annuli whose middle circles together have connected complement in $D_j$, as in [`has_handle_system`](../RemovableSingularityLean/Foundations/Genus.lean). These sizes need not be maximal.

By [Gallier and Xu, Lemma 6.1 and Theorems 6.2–6.3](https://cs.brynmawr.edu/~dxu/surfclassif.pdf#page=104), take $r_j=0$ for an orientable component. Otherwise write the crosscap number as $2k_j+r_j$ with $r_j=1$ or $2$. Put the holes in the base surface and take one meridian in each attached punctured torus. Their complement stays connected. The superlevel argument counts the full boundary, including the joins of the faces, and bounds the sum of these realized sizes by the genus hypothesis.

### 9. Outward index formula

For every compact $A\subseteq\mathbb R^3\times\mathbb R$, field $F$ continuous on $A$ and integer $j$ satisfying [`outward_winding_sum`](../RemovableSingularityLean/FiniteGenus/FoldSaddles.lean), one has $j=\chi(A)$. Locally $A$ is given by two regular $C^1$ equations and height at most one. The field lies in the kernel of the differential of the equations and equals the upward unit vector at height one. Thus it points strictly outward. Its zeros in $A$ are finite and $j$ sums their [local windings](../RemovableSingularityLean/FiniteGenus/FoldIndex.lean).

A full-rank parametrization at a zero gives a chart after restriction. A continuous left inverse of its derivative recovers the planar field. Its [boundary winding](../RemovableSingularityLean/FiniteGenus/IndexWinding.lean) equals the planar degree by [Hencl, Kauranen and Luisto, §2.2](https://arxiv.org/pdf/1804.03449#page=6). Under a coordinate change the two orientation signs cancel. [Furi, Pera and Spadini, §2.4](https://www.dma.unifi.it/~furi/lavori/pdf/FuPeSp-t1.pdf#page=12) and [Furi and Pera, Corollary 3.5](https://www.dma.unifi.it/~pera/lavori/FuPe-g.pdf#page=15) give additivity and the outward index theorem without global orientability. For passage to a smooth model see [Hirsch, Chapter 2 §3, Theorem 3.4](https://virtualmath1.stanford.edu/~ralph/math215b/Hirsch.pdf#page=67) with [Granja’s boundary correction](https://www.math.tecnico.ulisboa.pt/~ggranja/TD/08/Hirscherrata.pdf#page=4). The signed count applies the formula to the folded surfaces for the two signs.

In both formulas [`surfaceEuler`](../RemovableSingularityLean/FiniteGenus/CutEuler.lean) is the alternating sum of ordinary rational singular Betti numbers in degrees zero through two. Compact surfaces have finite two-dimensional cell models, so [Hatcher, Theorems 2.35 and 2.44](https://pi.math.cornell.edu/~hatcher/AT/AT-doublepage.pdf#page=78) identify this sum with Euler characteristic. Lean transports it from the folded model by homotopy invariance.

## Interpreting the definitions

The following comparisons concern the meaning of the [formal statements](STATEMENTS.md). They add no arguments to either removal theorem.

- **Two-sidedness.** For an embedded surface proper in the punctured unit ball, [`ts_two_sided`](../RemovableSingularityLean/LocalGeometry/TSTwoSided.lean) proves the existence of a unit normal and separation for each component. The stable proof uses the continuous normal directly in [`radial_last_selected`](../RemovableSingularityLean/StableRemoval/RadialLastSelected.lean). The alternative parity argument starting from a loop with one transverse crossing belongs to the written comparison for the genus hypothesis.
- **Invariance of domain (GEN-IOD v1).** [Kremer, Powell and Ruppik, Theorem 2.1](https://www.maths.gla.ac.uk/~mpowell/Topological-manifolds-lecture-notes-after-seminar.pdf#page=25) makes the image of an embedded open annulus in a boundaryless surface open, by applying the planar theorem in charts. The separate lemma [`genus_sum_le_iff_regular_superlevel_maxima`](../RemovableSingularityLean/FiniteGenus/GenusCorrespondence.lean) takes this consequence explicitly for its reverse direction.
- **Orientable genus (GEN-OR v1).** For a compact connected orientable surface with $b$ boundary circles, [Gallier and Xu, Lemma 6.1 and Theorem 6.2](https://cs.brynmawr.edu/~dxu/surfclassif.pdf#page=100) and [Putman, Theorem 7.1](https://academicweb.nd.edu/~andyp/notes/ClassificationSurfacesLong.pdf#page=19) give the classification and $\chi=2-2g-b$. Cutting along $k$ disjoint annular cores with connected complement preserves $\chi$ and adds $2k$ boundary circles, hence $k\leq g$. The standard model realizes $g$ such cuts. This identification of the maximum with ordinary genus in `topthm` is a written comparison.
- **Variations and area (VAR-LOC v1 and VAR-AREA v1).** The coordinate interpretation uses local graphs, the variational equation for flows and parallel transport, together with the Gram determinant formula for the area of an injective regular patch. See [Teschl, Theorem 2.10](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=57) and [Simon, Chapter 1 §2 and Chapter 2 §3](https://web.stanford.edu/class/math285/ts-gmt.pdf#page=30). For the formal stability comparison see [PlaneStability](../RemovableSingularityLean/StableRemoval/PlaneStability.lean).

## Where the paper uses the inputs

In Section 3, the constant-coefficient problem gives a linear right inverse for the correction on the unit disk. Extension supplies boundary data and Schauder regularity upgrades the strong solution. Construction of the nonlinear family, its parameter dependence and the comparison argument belong to the proof. In the finite-genus argument the curve and bicollar results concern interior level components. Classification is used on compact pieces and the index formula on a surface with an outward field. Neither supplies a bound on the number of ends. Section 4 uses the planar inequalities after reduction to scalar equations, with the weak estimate applied on interior disks. See the table above for the distinct consumers.

The cuts used to define finite genus, the meaning of the flow tests and the normal description of the integrand are discussed separately in the paper. Mathematical identifications with familiar conventions are outside the list of nine bound arguments.
