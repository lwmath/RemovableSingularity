/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphConnection
public import Mathlib.Analysis.ODE.Basic
import RemovableSingularityLean.LocalGeometry.GraphParallel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp

/-!
# Speed and arclength of a graph geodesic

§2. The velocity is parallel along a spray solution, so its
graph norm is constant. Positive speed gives an affine change to arclength,
including within-interval derivatives at the two endpoints.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a b c : ℝ} {U : Set E} {u : E → ℝ} {z : ℝ → E × E}

/-- The squared graph speed stays constant on any closed segment. -/
theorem graphMetric_eq_initial_of_graphSpray (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) (Icc a b))
    (hm : ∀ t ∈ Icc a b, (z t).1 ∈ U) :
    ∀ t ∈ Icc a b, graphMetric (fderiv ℝ u (z t).1) (z t).2 (z t).2 =
      graphMetric (fderiv ℝ u (z a).1) (z a).2 (z a).2 := by
  let g := fun t => graphMetric (fderiv ℝ u (z t).1) (z t).2 (z t).2
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt g 0 (Icc a b) t := by
    have hp := ((hu.fderiv_of_isOpen ho (m := 1) (by decide)).contDiffAt
      (ho.mem_nhds (hm t ht))).differentiableAt one_ne_zero
    have hx : HasDerivWithinAt (fun r => (z r).1) (z t).2 (Icc a b) t :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
    have hv : HasDerivWithinAt (fun r => (z r).2)
        (-(graphGamma u (z t)) (z t).2) (Icc a b) t :=
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
    exact hasDerivWithinAt_graphMetric_parallel (hp.hasFDerivAt.comp_hasDerivWithinAt t hx) hv hv
  intro t ht
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun _ => 0) (C := 0) hd (fun _ _ => le_of_eq norm_zero)
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, g] using h

/-- An affine reparametrization of a spray solution rescales the velocity
by its slope. The acceleration scales quadratically. -/
theorem graphSpray_affine {I J : Set ℝ} {f : ℝ → ℝ}
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hf : MapsTo f J I) (hd : ∀ t ∈ J, HasDerivWithinAt f c J t) :
    IsIntegralCurveOn (fun t => ((z (f t)).1, c • (z (f t)).2)) (fun _ => graphSpray u) J := by
  intro t ht
  have h := (hz (f t) (hf ht)).scomp t (hd t ht) hf
  have hx : HasDerivWithinAt (fun r => (z (f r)).1) (c • (z (f t)).2) J t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h
  have hv : HasDerivWithinAt (fun r => (z (f r)).2)
      (c • -(graphGamma u (z (f t))) (z (f t)).2) J t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h
  refine (hx.prodMk (hv.const_smul c)).congr_deriv ?_
  simp only [graphSpray, graphGamma, graphConnection, ContinuousLinearMap.smulRight_apply,
    map_smul, smul_apply, smul_eq_mul, mul_smul, smul_neg]

/-- At positive speed on an ordered interval, an arclength parametrization
joins the same endpoints. The rescaling identity itself needs no order hypothesis. -/
theorem exists_unit_ray_of_graphSpray (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) (Icc a b))
    (hm : ∀ t ∈ Icc a b, (z t).1 ∈ U) (hc : 0 < c)
    (hs : graphMetric (fderiv ℝ u (z a).1) (z a).2 (z a).2 = c ^ 2) :
    ∃ w : ℝ → E × E, (w 0).1 = (z a).1 ∧ (w ((b - a) * c)).1 = (z b).1 ∧
      IsIntegralCurveOn w (fun _ => graphSpray u) (Icc 0 ((b - a) * c)) ∧
      (∀ t ∈ Icc 0 ((b - a) * c), (w t).1 ∈ U) ∧
      ∀ t ∈ Icc 0 ((b - a) * c), graphMetric (fderiv ℝ u (w t).1) (w t).2 (w t).2 = 1 := by
  let f := fun t => t / c + a
  have hf : MapsTo f (Icc 0 ((b - a) * c)) (Icc a b) := fun _ ht =>
    ⟨le_add_of_nonneg_left (div_nonneg ht.1 hc.le),
      le_sub_iff_add_le.mp ((div_le_iff₀ hc).mpr ht.2)⟩
  have hd (t : ℝ) (_ : t ∈ Icc 0 ((b - a) * c)) :
      HasDerivWithinAt f c⁻¹ (Icc 0 ((b - a) * c)) t := by
    simpa only [one_div] using (((hasDerivAt_id' t).div_const c).add_const a).hasDerivWithinAt
  refine ⟨_, ?_, ?_, graphSpray_affine hz hf hd, fun _ ht => hm _ (hf ht), ?_⟩
  · simp only [f, zero_div, zero_add]
  · simp only [f, mul_div_cancel_right₀ _ hc.ne', sub_add_cancel]
  · intro t ht
    have h := (graphMetric_eq_initial_of_graphSpray ho hu hz hm _ (hf ht)).trans hs
    simp only [← graphMetricForm_apply, map_smul, smul_apply, smul_eq_mul]
    rw [graphMetricForm_apply, h]
    field_simp

end RemovableSingularityLean.LocalGeometry
