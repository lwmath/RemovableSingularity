/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFanArea
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Angular integral of the initial trace

§5. Integrate the initial term over the angular interval.
Tonelli applies to the weighted energy on the fan. The area formula
then transfers this energy to the surface with its normalization.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal Real RealInnerProductSpace

local notation "Q" => ℝ × ℝ

theorem flux_trace_integral {S U : Set E3} {p a b : E3} {d δ : ℝ} {A : Q → E3 × E3}
    {D : Set Q} {j : Q → ℝ} {g : E3 → ℝ≥0∞} {C : ℝ≥0∞} {w : ℝ → ℝ≥0∞}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π))
    (hD : IsSigmaCompact D) (hsub : D ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π)
    (he : ∀ q ∈ D, intrinsicEDist S p (A q).1 = ENNReal.ofReal q.1)
    (hj : ∀ q ∈ D, let L := fderiv ℝ (fun y => (A y).1) q
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
      ⟪L (0,1), L (0,1)⟫ = j q ^ 2 ∧ q.1/2 ≤ j q)
    (hg : AEMeasurable (fun q => g (A q).1) (volume.restrict D))
    (hray : ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π →
      w θ ≤ C * ∫⁻ r in {r | (r,θ) ∈ D}, g (A (r,θ)).1 * ENNReal.ofReal (j (r,θ))) :
    let P := fun q => (A q).1
    ENNReal.ofReal svAreaFactor * (∫⁻ θ in Ioc (-π) π, w θ) ≤
      C * ∫⁻ y in P '' D, g y ∂surfaceMeasure E3 := by
  intro P
  have hm : MeasurableSet D := by
    obtain ⟨K,hK,hcov⟩ := hD
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hjm : AEMeasurable j (volume.restrict D) := by
    refine (measurable_fderiv_apply_const ℝ P (0,1)).norm.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem hm] with q hq
    obtain ⟨_,_,ha,hlo⟩ := hj q hq
    rw [real_inner_self_eq_norm_sq] at ha
    exact (sq_eq_sq₀ (norm_nonneg _) ((half_pos (hsub hq).1.1).trans_le hlo).le).mp ha
  let u := fun q => g (P q) * ENNReal.ofReal (j q)
  have hu : AEMeasurable (D.indicator u) (volume.prod volume) :=
    (aemeasurable_indicator_iff hm).mpr (hg.mul hjm.ennreal_ofReal)
  have hslice (θ : ℝ) :
      (∫⁻ r, D.indicator u (r,θ)) = ∫⁻ r in {r | (r,θ) ∈ D}, u (r,θ) := by
    have hsec : MeasurableSet {r | (r,θ) ∈ D} :=
      hm.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator hsec]
    exact lintegral_congr fun r =>
      (indicator_comp_right (fun t => (t,θ)) (s := D) (g := u) (x := r)).symm
  rw [(flux_fan_area hs hp ho hδ hA h0 hinj hD hsub he hj).2 g,mul_left_comm C]
  refine mul_le_mul_right ?_ _
  change (∫⁻ θ in Ioc (-π) π, w θ) ≤ C * ∫⁻ q in D, u q
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator hm,Measure.volume_eq_prod,
    lintegral_prod_symm _ hu,← lintegral_const_mul'' C hu.lintegral_prod_left']
  apply lintegral_mono_ae
  filter_upwards [hray] with θ hθ
  by_cases h : θ ∈ Ioc (-π) π
  · rw [indicator_of_mem h,hslice]
    exact hθ h
  rw [indicator_of_notMem h]
  exact zero_le

end RemovableSingularityLean.IntrinsicFlux
