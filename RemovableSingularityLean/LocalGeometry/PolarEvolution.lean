/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarTransport
public import RemovableSingularityLean.LocalGeometry.PolarCovariant
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Uniqueness for the angular covariant pair

§2. The scalar solution times the transported normal within
the tangent plane solves the full system. Use uniqueness starting at the
left endpoint of the segment.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


open scoped NNReal

theorem hasDerivAt_polar_product {u : E → ℝ} {z : ℝ → E × E}
    {N : ℝ → E} {j d : ℝ → ℝ} {t : ℝ}
    (hj : HasDerivAt j (d t) t)
    (hd : HasDerivAt d (-graphRayCurvature u z t * j t) t)
    (hn : HasDerivAt N (-(graphGamma u (z t)) (N t)) t)
    (ho : graphMetric (fderiv ℝ u (z t).1) (z t).2 (N t) = 0) :
    HasDerivAt (fun s => (j s • N s, d s • N s))
      (polarSystem u (z t) (j t • N t, d t • N t)) t := by
  refine ((hj.smul hn).prodMk (hd.smul hn)).congr_deriv ?_
  have h : graphMetric (fderiv ℝ u (z t).1) (z t).2 (j t • N t) = 0 := by
    rw [← graphMetricForm_apply, map_smul, graphMetricForm_apply, ho, smul_zero]
  rw [polarSystem_apply, h, zero_smul, sub_zero, graphRayCurvature, neg_mul,
    neg_smul, mul_smul, map_smul, map_smul, smul_neg, smul_neg, add_comm, sub_eq_add_neg,
    sub_eq_add_neg]

private theorem eqOn_linear_segment {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} {A : ℝ → X →L[ℝ] X} {f g : ℝ → X} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T))
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt f (A t (f t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt g (A t (g t)) t)
    (he : f 0 = g 0) : EqOn f g (Icc 0 T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K : ℝ≥0 := ⟨C, (norm_nonneg _).trans (hC 0 (left_mem_Icc.mpr hT))⟩
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t => A t)
    (s := fun _ => univ) (K := K) ?_
    (fun t ht => (hx t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _) he
  intro t ht
  have hb : ‖A t‖₊ ≤ K := hC t (Ico_subset_Icc_self ht)
  exact ((A t).lipschitzWith.weaken hb).lipschitzOnWith
/-- Compare solutions in the original coordinates without any change of
frame at the subdivision points. -/
theorem eqOn_polarSystem {u : E → ℝ} {U : Set E} {T : ℝ} {z X Y : ℝ → E × E}
    (hT : 0 ≤ T) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hc : ContinuousOn z (Icc 0 T)) (hm : ∀ t ∈ Icc 0 T, (z t).1 ∈ U)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt X (polarSystem u (z t) (X t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt Y (polarSystem u (z t) (Y t)) t)
    (he : X 0 = Y 0) : EqOn X Y (Icc 0 T) :=
  eqOn_linear_segment hT (continuousOn_polarSystem ho hu hc hm) hx hy he

end RemovableSingularityLean.LocalGeometry
