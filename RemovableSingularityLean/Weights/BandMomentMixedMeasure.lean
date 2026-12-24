/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mixed estimate with the radial measure

§6 and §7. Use the same cutoff, profile and
inverse square moment in the cube estimate and the annular residual.
The surface density includes the inverse square of the distance
to the origin exactly once.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory OneSidedCurvature LocalGeometry
open scoped ENNReal

local notation "μ" => surfaceMeasure E3

theorem band_moment_measure {S A : Set E3} {f g : E3 → ℝ}
    (hs : MeasurableSet S) (hm : MeasurableSet A) (ha : A ⊆ S) (hi : IntegrableOn g S μ)
    (hz : ∀ x ∈ S \ A, g x = 0)
    (he : ∀ x ∈ A, g x = ‖x‖^(-2:ℝ) * f x) :
    IntegrableOn f A radialMeasure ∧
      (∫ x in A, f x ∂radialMeasure) = ∫ x in S, g x ∂μ := by
  let d := fun x : E3 => ENNReal.ofReal (‖x‖ ^ (-2 : ℝ))
  have hd : Measurable d := (measurable_norm.pow_const (-2 : ℝ)).ennreal_ofReal
  have hf : ∀ᵐ x ∂(μ).restrict A, d x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : (fun x => (d x).toReal • f x) =ᵐ[(μ).restrict A] g := by
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [he x hx,show (d x).toReal = _ from ENNReal.toReal_ofReal
      (rpow_nonneg (norm_nonneg x) (-2:ℝ)),smul_eq_mul]
  rw [IntegrableOn,radialMeasure,restrict_withDensity hm,
    integrable_withDensity_iff_integrable_smul' hd hf,integral_withDensity_eq_integral_toReal_smul hd hf]
  have hzero : (∫ x in S, g x ∂μ) = ∫ x in A, g x ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs ha hz
  exact ⟨(hi.mono_set ha).congr heq.symm,(integral_congr_ae heq).trans hzero.symm⟩

theorem band_moment_mixed_measure {S : Set E3} {δ : ℕ → ℝ} {M η ζ e τ K : ℝ} {j : ℕ}
    {χ W m : E3 → ℝ} {φ : ℝ → ℝ} (hζ : ζ ≤ τ/2) (he : e ≤ τ/2) (hτ : 0 ≤ τ) :
    let U := countCore S M δ j
    let d := relativeCurvatureRadius S
    let ψ := bandPsi φ η (bandCutoff (δ (j+1)*M)/1000)
    let T := fun x => χ x^2 * bandMomentDensity S W φ η M δ j x
    let Y := fun x => χ x^2 * W x * ψ (d x) * |m x|
    let b := fun x => χ x^2 * ψ (d x)
    let w := U.indicator (fun x => ‖x‖^(-2:ℝ) * b x * W x)
    let r := fun x => 1/(d x)^2
    let f := fun x => (w x * 1)*r x
    let g := fun x => (w x * 1)*|m x|
    MeasurableSet S → MeasurableSet U → (∀ x ∈ U, 0 < W x) →
    (∀ x ∈ U, |m x| ∈ Icc 0 (K*r x)) →
    IntegrableOn g S μ → IntegrableOn f S μ →
    (∫ x in S, g x ∂μ) ≤ (ζ+e)*(∫ x in S, f x ∂μ) + e →
    IntegrableOn T U radialMeasure ∧ IntegrableOn Y U radialMeasure ∧
      (∫ x in U, Y x ∂radialMeasure) ≤ τ*((∫ x in U, T x ∂radialMeasure)+1) ∧
      ∀ β ∈ Icc (0:ℝ) 1, ∀ x ∈ U, β*|m x| ≤ K/(d x)^2 := by
  intro U d ψ T Y b w r f g hs hU hw hm hg hf hmix
  have ha : U ⊆ S := fun _ hx => hx.1.1
  obtain ⟨hi,hT⟩ := band_moment_measure (f := T) hs hU ha hf
    (fun x hx => by simp [f,w,hx.2]) (by
      intro x hx
      change f x = ‖x‖^(-2:ℝ) * (χ x^2 * (W x * d x^(-2:ℝ) * ψ (d x)))
      unfold f w r b
      rw [indicator_of_mem hx,rpow_neg (show 0 ≤ d x from div_nonneg ENNReal.toReal_nonneg (norm_nonneg x)),
        rpow_two]
      ring)
  obtain ⟨hi',hY⟩ := band_moment_measure (f := Y) hs hU ha hg
    (fun x hx => by simp [g,w,hx.2]) (by
      intro x hx
      unfold g w b Y
      rw [indicator_of_mem hx]
      ring)
  refine ⟨hi,hi',?_,?_⟩
  · have hn : 0 ≤ (∫ x in U, T x ∂radialMeasure) := setIntegral_nonneg hU fun x hx => by
      change 0 ≤ χ x^2 * (W x * d x^(-2:ℝ) * ψ (d x))
      have hd : 0 ≤ d x := div_nonneg ENNReal.toReal_nonneg (norm_nonneg x)
      have hp : 0 < ψ (d x) := exp_pos _
      have h := hw _ hx
      positivity
    rw [← hT,← hY] at hmix
    linarith only [hmix,he,hτ,mul_le_mul_of_nonneg_right
      (show ζ+e ≤ τ by linarith only [hζ,he]) hn]
  intro β hβ x hx
  exact ((mul_le_of_le_one_left (abs_nonneg _) hβ.2).trans (hm x hx).2).trans_eq
    (by unfold r;ring)

end RemovableSingularityLean.Weights