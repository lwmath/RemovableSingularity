/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinExtend
public import RemovableSingularityLean.LocalGeometry.MinRegular
public import RemovableSingularityLean.LocalGeometry.MinDistanceArea

/-!
# The cut locus has zero area in the regular range

§2. Use the definition by failure of minimizing extension. We also
control the full set where there is no single minimizing branch on a
neighborhood. Both sets are contained in the nondifferentiability set
of the pulled-back intrinsic distance.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open OneSidedCurvature
open scoped ENNReal NNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {u : E → ℝ} {U K : Set E} {X : E → Space} {S : Set Space}
  {x y : E} {R T : ℝ}

local notation "d" => chartDistance S (X x) X

/-- Endpoints of positive length minimizing segments that cannot be
extended, in the same direction, as minimizing segments. -/
@[expose] def graphCutLocus (u : E → ℝ) (U : Set E) (X : E → Space)
    (S : Set Space) (x : E) (R : ℝ) : Set E :=
  {y | y ∈ U ∧ ∃ (T : ℝ) (z : ℝ → E × E), 0 < T ∧ T < R ∧
    IsUnitGraphRay u U x y T z ∧ intrinsicEDist S (X x) (X y) = ENNReal.ofReal T ∧
    ¬ ExtendsMinimizing u U X S x T z}

/-- Exceptional endpoints for local uniqueness, excluding the center. -/
@[expose] def graphBranchFailure (u : E → ℝ) (U : Set E) (X : E → Space)
    (S : Set Space) (x : E) (R : ℝ) : Set E :=
  {y | y ∈ U ∧ y ≠ x ∧ intrinsicEDist S (X x) (X y) < ENNReal.ofReal R ∧
    ¬ HasMinimizingBranch u U X S x y}

theorem IsMetricGraph.not_differentiableAt_cut (h : IsMetricGraph u U X S)
    (hd : Module.finrank ℝ E = 2) (hx : x ∈ U) (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : GraphBallInside X S x R K) (hr : HasRegularGraphRays u U K x R)
    (hy : y ∈ graphCutLocus u U X S x R ∪ graphBranchFailure u U X S x R) :
    ¬ DifferentiableAt ℝ (chartDistance S (X x) X) y := by
  intro hdiff
  rcases hy with ⟨hy, T, z, ht, hl, hz, he, hn⟩ | ⟨hy, hne, hlt, hn⟩
  · have hne : y ≠ x := by
      intro e
      rw [e, intrinsicEDist_self (h.2.2.2.1 hx)] at he
      exact (ENNReal.ofReal_pos.mpr ht).ne he
    have hlt := he.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le |>.mpr hl)
    have hT : T = d y := by rw [chartDistance, he, ENNReal.toReal_ofReal ht.le]
    rw [hT] at hz hn
    exact hn (h.extendsMinimizing hd hx hk hKU hi hr hy hne hlt hdiff hz)
  · exact hn (h.hasMinimizingBranch hd hx hk hKU hi hr hy hne hlt hdiff)

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Surface area zero, including failure of a single minimizing branch
with C² radius and C¹ initial velocity. The C¹ parametrization carries
the C¹ metric induced by the C² height function. -/
theorem surfaceMeasure_graph_cut_union {u : Plane → ℝ} {U K : Set Plane}
    {X : Plane → Space} {x : Plane}
    (h : IsMetricGraph u U X S) (hx : x ∈ U) (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : GraphBallInside X S x R K) (hr : HasRegularGraphRays u U K x R) :
    surfaceMeasure Space (X '' (graphCutLocus u U X S x R ∪ graphBranchFailure u U X S x R)) = 0 := by
  have hd : Module.finrank ℝ Plane = 2 := by simp
  have hs : graphCutLocus u U X S x R ∪ graphBranchFailure u U X S x R ⊆ U :=
    union_subset (fun _ hy => hy.1) (fun _ hy => hy.1)
  apply surfaceMeasure_image_null_of_graph h.1 h.2.2.1 hs
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_differentiableAt_chartDistance h.1 h.2.2.1 h.2.2.2.1 (X x)] with y hy
  intro he
  exact h.not_differentiableAt_cut hd hx hk hKU hi hr he (hy (hs he))

/-- The comparison radius depends on the curvature ceiling alone. The closed
ball lies in the chart image of K, with curvature bounded on all of K. -/
theorem exists_graph_cut_radius (C : ℝ) :
    ∃ r > 0, ∀ {u : Plane → ℝ} {U K : Set Plane} {X : Plane → Space} {S : Set Space}
      {x : Plane} {R : ℝ}, IsMetricGraph u U X S → x ∈ U → IsCompact K → K ⊆ U →
      GraphBallInside X S x R K → 0 < R → R ≤ r →
      (∀ y ∈ K, graphGauss (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y) ≤ C) →
      surfaceMeasure Space (X '' graphCutLocus u U X S x R) = 0 ∧
      surfaceMeasure Space (X '' graphBranchFailure u U X S x R) = 0 := by
  obtain ⟨r, hr, hreg⟩ := exists_regular_graph_rays (E := Plane) C
  refine ⟨r, hr, ?_⟩
  intro u U K X S x R h hx hk hKU hi _ hR hC
  have hzero := surfaceMeasure_graph_cut_union h hx hk hKU hi
    (hreg (by simp) h.1 h.2.1 hKU hR hC)
  exact ⟨measure_mono_null (image_mono subset_union_left) hzero,
    measure_mono_null (image_mono subset_union_right) hzero⟩

end RemovableSingularityLean.LocalGeometry
