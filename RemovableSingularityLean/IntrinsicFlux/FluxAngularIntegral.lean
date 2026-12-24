/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFanArea
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Integrating the radial inequality over a minimizing fan

§5. The positive Jacobi factor on the polar domain equals
the norm of the angular derivative. Integrating the weighted sections
and applying the fan area formula preserves the radial constant.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal Real RealInnerProductSpace

local notation "Q" => ℝ × ℝ

private theorem flux_angle_ae {D : Set Q} {f g : Q → ℝ≥0∞} {C : ℝ≥0∞}
    (hm : MeasurableSet D) (hf : AEMeasurable f (volume.restrict D))
    (hg : AEMeasurable g (volume.restrict D))
    (h : ∀ᵐ θ : ℝ, (∫⁻ r in {r | (r, θ) ∈ D}, f (r, θ)) ≤
      C * ∫⁻ r in {r | (r, θ) ∈ D}, g (r, θ)) :
    (∫⁻ q in D, f q) ≤ C * ∫⁻ q in D, g q := by
  have slice (u : Q → ℝ≥0∞) (θ : ℝ) :
      (∫⁻ r, D.indicator u (r, θ)) = ∫⁻ r in {r | (r, θ) ∈ D}, u (r, θ) := by
    have hs : MeasurableSet {r | (r,θ) ∈ D} :=
      hm.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator hs]
    apply lintegral_congr
    intro r
    by_cases hr : (r, θ) ∈ D <;> simp [hr]
  have hf' : AEMeasurable (D.indicator f) (volume.prod volume) :=
    (aemeasurable_indicator_iff hm).mpr hf
  have hg' : AEMeasurable (D.indicator g) (volume.prod volume) :=
    (aemeasurable_indicator_iff hm).mpr hg
  rw [← lintegral_indicator hm, ← lintegral_indicator hm, Measure.volume_eq_prod,
    lintegral_prod_symm _ hf', lintegral_prod_symm _ hg',
    ← lintegral_const_mul'' C hg'.lintegral_prod_left']
  apply lintegral_mono_ae
  filter_upwards [h] with θ hθ
  simpa only [slice] using hθ

theorem flux_angular_integral {S U : Set E3} {p a b : E3} {d δ : ℝ} {A : Q → E3 × E3}
    {D : Set Q} {j : Q → ℝ} {f g : E3 → ℝ≥0∞} {C : ℝ≥0∞}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π))
    (hD : IsSigmaCompact D) (hsub : D ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π)
    (he : ∀ q ∈ D, intrinsicEDist S p (A q).1 = ENNReal.ofReal q.1)
    (hj : ∀ q ∈ D, let L := fderiv ℝ (fun y => (A y).1) q
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
      ⟪L (0,1), L (0,1)⟫ = j q ^ 2 ∧ q.1/2 ≤ j q)
    (hf : AEMeasurable (fun q => f (A q).1) (volume.restrict D))
    (hg : AEMeasurable (fun q => g (A q).1) (volume.restrict D))
    (hray : ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π →
      (∫⁻ r in {r | (r,θ) ∈ D}, f (A (r,θ)).1 * ENNReal.ofReal (j (r,θ))) ≤
        C * ∫⁻ r in {r | (r,θ) ∈ D}, g (A (r,θ)).1 * ENNReal.ofReal (j (r,θ))) :
    let P := fun q => (A q).1
    (∫⁻ y in P '' D, f y ∂surfaceMeasure E3) ≤
      C * ∫⁻ y in P '' D, g y ∂surfaceMeasure E3 := by
  intro P
  have hm : MeasurableSet D := by
    obtain ⟨K,hK,hcov⟩ := hD
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hjc : ContinuousOn j D := by
    have hc : ContinuousOn (fun q => ‖fderiv ℝ P q (0,1)‖) D := by
      intro q hq
      have ht : q.1 ∈ Ioo (-δ) (2*d) :=
        ⟨(neg_lt_zero.mpr hδ).trans (hsub hq).1.1, (hsub hq).1.2⟩
      have hP : ContDiffAt ℝ 1 P q := (hA.position ht q.2).1
      exact ((hP.continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).norm.continuousWithinAt
    refine hc.congr fun q hq => ?_
    obtain ⟨_,_,ha,hlo⟩ := hj q hq
    rw [real_inner_self_eq_norm_sq] at ha
    have hpos := (half_pos (hsub hq).1.1).trans_le hlo
    exact ((sq_eq_sq₀ (norm_nonneg _) hpos.le).mp ha).symm
  have hjm : AEMeasurable j (volume.restrict D) := hjc.aemeasurable hm
  have harea := (flux_fan_area hs hp ho hδ hA h0 hinj hD hsub he hj).2
  rw [harea f,harea g,mul_left_comm C]
  refine mul_le_mul_right (flux_angle_ae hm (hf.mul hjm.ennreal_ofReal)
    (hg.mul hjm.ennreal_ofReal) ?_) _
  filter_upwards [hray] with θ hr
  by_cases hθ : θ ∈ Ioc (-π) π
  · exact hr hθ
  have hempty : {r | (r,θ) ∈ D} = ∅ :=
    eq_empty_of_forall_notMem fun _ hr => hθ (hsub hr).2
  rw [hempty,setLIntegral_empty]
  exact zero_le

end RemovableSingularityLean.IntrinsicFlux
