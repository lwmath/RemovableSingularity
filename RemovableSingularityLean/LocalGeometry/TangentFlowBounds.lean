/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphParallel
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Speed and displacement in a tangent graph

§2. On any forward geodesic segment contained in a C² tangent graph,
the graph speed equals the initial Euclidean speed. Integration of the
coordinate speed bound controls the distance to the center.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {U : Set E} {z : ℝ → E × E} {v : E} {T : ℝ}

local notation "I" => Icc 0 T

/-- Conservation of the squared speed, with one-sided derivatives at the endpoints. -/
theorem graphMetric_velocity_eq_initial (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hm : ∀ t ∈ I, (z t).1 ∈ U) {t : ℝ} (ht : t ∈ I) :
    graphMetric (fderiv ℝ u (z t).1) (z t).2 (z t).2 =
      graphMetric (fderiv ℝ u (z 0).1) (z 0).2 (z 0).2 := by
  let g := fun s => graphMetric (fderiv ℝ u (z s).1) (z s).2 (z s).2
  have hd (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt g 0 I s := by
    have hp := ((hu.fderiv_of_isOpen ho (m := 1) (by decide)).contDiffAt
      (ho.mem_nhds (hm s hs))).differentiableAt one_ne_zero
    have hx : HasDerivWithinAt (fun r => (z r).1) (z s).2 I s :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)
    have hv : HasDerivWithinAt (fun r => (z r).2) (-(graphGamma u (z s)) (z s).2) I s :=
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)
    exact hasDerivWithinAt_graphMetric_parallel (hp.hasFDerivAt.comp_hasDerivWithinAt s hx) hv hv
  have h := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun _ => 0) (C := 0)
    hd (fun _ _ => le_of_eq norm_zero) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

/-- Until a geodesic leaves a tangent graph, its Euclidean coordinate speed
is at most its initial speed, and its position obeys the corresponding linear bound. -/
theorem tangent_graph_flow_bounds (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (h0 : fderiv ℝ u 0 = 0) (he : z 0 = (0, v))
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hm : ∀ t ∈ I, (z t).1 ∈ U) {t : ℝ} (ht : t ∈ I) :
    ‖(z t).2‖ ≤ ‖v‖ ∧ ‖(z t).1‖ ≤ ‖v‖ * t := by
  have hv (s : ℝ) (hs : s ∈ I) : ‖(z s).2‖ ≤ ‖v‖ := by
    have hg := graphMetric_velocity_eq_initial ho hu hz hm hs
    simp only [he, h0, graphMetric, real_inner_self_eq_norm_sq,
      zero_apply, zero_mul, add_zero] at hg
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (mul_self_nonneg _)).trans_eq hg)
      (norm_nonneg v)
  have hx (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (fun r => (z r).1) (z s).2 I s :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)
  have h := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hx hv
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  refine ⟨hv t ht, ?_⟩
  simpa only [he, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] using h

end RemovableSingularityLean.LocalGeometry
