/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentFlow
import RemovableSingularityLean.LocalGeometry.GraphUniqueness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Radial differentiation of the tangent graph exponential

§2. Reparametrization of a spray trajectory and uniqueness give
the radial restriction of the time-one map. Its radial derivative is the
velocity, including at the center.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {R : ℝ} {z : E → ℝ → E × E} {v : E} {t : ℝ}

local notation "B" => ball (0 : E) R
local notation "I" => Icc (0 : ℝ) 1

omit [FiniteDimensional ℝ E] in
private theorem tangent_smul_mem_ball (hv : v ∈ B) (ht : t ∈ I) : t • v ∈ B := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt (mem_ball_zero_iff.mp hv)

/-- The graph spray equations are invariant under constant changes of time
when velocity is scaled accordingly. -/
theorem isIntegralCurveOn_graphSpray_smul {y : ℝ → E × E}
    (hy : IsIntegralCurveOn y (fun _ => graphSpray u) I) (ht : t ∈ I) :
    IsIntegralCurveOn (fun s => ((y (t * s)).1, t • (y (t * s)).2))
      (fun _ => graphSpray u) I := by
  have hm : MapsTo (fun s => t * s) I I :=
    fun _ h => ⟨mul_nonneg ht.1 h.1, (mul_le_of_le_one_left h.1 ht.2).trans h.2⟩
  intro s hs
  have hx : HasDerivWithinAt (fun r => (y r).1) (y (t * s)).2 I (t * s) :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt _ (hy _ (hm hs))
  have hv : HasDerivWithinAt (fun r => (y r).2)
      (-(graphGamma u (y (t * s))) (y (t * s)).2) I (t * s) :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt _ (hy _ (hm hs))
  have hd : HasDerivWithinAt (fun r => t * r) t I s :=
    (((hasDerivAt_id' s).const_mul t).congr_deriv (mul_one t)).hasDerivWithinAt
  refine ((hx.scomp s hd hm).prodMk ((hv.scomp s hd hm).const_smul t)).congr_deriv ?_
  simp only [graphSpray, graphGamma, graphConnection, ContinuousLinearMap.smulRight_apply,
    map_smul, smul_apply, smul_eq_mul, smul_neg, smul_smul, mul_assoc]

/-- Points on the radial segment are time-one endpoints of the scaled initial data. -/
theorem tangent_graph_flow_smul (hd : Module.finrank ℝ E = 2) (hu : ContDiffOn ℝ 2 u B)
    (hz : ∀ w ∈ B, z w 0 = (0, w) ∧ IsIntegralCurveOn (z w) (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (z w s).1 ∈ B) (hv : v ∈ B) (ht : t ∈ I) :
    z (t • v) 1 = ((z v t).1, t • (z v t).2) := by
  obtain ⟨he, hsol, hm⟩ := hz v hv
  obtain ⟨he', hsol', hm'⟩ := hz _ (tangent_smul_mem_ball hv ht)
  have heq := eqOn_graph_integralCurve hd isOpen_ball hu (convex_Icc 0 1) hsol'
    (isIntegralCurveOn_graphSpray_smul hsol ht) hm'
    (fun s hs => hm _ ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩)
    (left_mem_Icc.mpr zero_le_one) (by simp only [he', mul_zero, he])
  simpa only [mul_one] using heq (right_mem_Icc.mpr zero_le_one)

/-- The derivative in the initial radial direction is the coordinate velocity. -/
theorem fderiv_tangent_graph_flow_smul (hd : Module.finrank ℝ E = 2) (hu : ContDiffOn ℝ 2 u B)
    (hz : ∀ w ∈ B, z w 0 = (0, w) ∧ IsIntegralCurveOn (z w) (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (z w s).1 ∈ B)
    (hc : ContDiffOn ℝ 1 (fun w => (z w 1).1) B) (hv : v ∈ B) (ht : t ∈ I) :
    fderiv ℝ (fun w => (z w 1).1) (t • v) v = (z v t).2 := by
  have hf := hc.differentiableOn_one.differentiableAt
    (isOpen_ball.mem_nhds (tangent_smul_mem_ball hv ht))
  have hs : HasDerivAt (fun s : ℝ => s • v) v t :=
    ((hasDerivAt_id' t).smul_const v).congr_deriv (one_smul _ v)
  have hdv := hf.hasFDerivAt.comp_hasDerivAt t hs
  have hx : HasDerivWithinAt (fun s : ℝ => (z (s • v) 1).1) (z v t).2 I t := by
    have h : HasDerivWithinAt (fun s => (z v s).1) (z v t).2 I t :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt _ ((hz v hv).2.1 t ht)
    refine h.congr_of_mem ?_ ht
    intro s hs
    rw [tangent_graph_flow_smul hd hu hz hv hs]
  have hI := uniqueDiffOn_Icc_zero_one t ht
  exact (hdv.hasDerivWithinAt.derivWithin hI).symm.trans (hx.derivWithin hI)

/-- The tangent graph exponential has identity derivative at the origin. -/
theorem hasFDerivAt_tangent_graph_flow_zero (hd : Module.finrank ℝ E = 2)
    (hR : 0 < R) (hu : ContDiffOn ℝ 2 u B)
    (hz : ∀ w ∈ B, z w 0 = (0, w) ∧ IsIntegralCurveOn (z w) (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (z w s).1 ∈ B)
    (hc : ContDiffOn ℝ 1 (fun w => (z w 1).1) B) :
    HasFDerivAt (fun w => (z w 1).1) (ContinuousLinearMap.id ℝ E) 0 := by
  let L := fderiv ℝ (fun w => (z w 1).1) 0
  have he : ⇑L =ᶠ[𝓝 0] id := by
    filter_upwards [ball_mem_nhds (0 : E) hR] with w hw
    simpa only [L, zero_smul, (hz w hw).1, id_eq] using
      fderiv_tangent_graph_flow_smul hd hu hz hc hw (left_mem_Icc.mpr zero_le_one)
  have hL : L = ContinuousLinearMap.id ℝ E :=
    L.hasFDerivAt.unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)
  rw [← hL]
  exact (hc.differentiableOn_one.differentiableAt (ball_mem_nhds 0 hR)).hasFDerivAt

end RemovableSingularityLean.LocalGeometry
