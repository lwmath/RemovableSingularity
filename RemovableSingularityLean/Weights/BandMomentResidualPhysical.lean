/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentResidualIntegrable
public import RemovableSingularityLean.Weights.BandCurlScaleArea
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both residuals on a selected annulus

§7. Pull the two almost everywhere bounds back by
the same dilation. Use compactness only to restrict the divergence
to the support of the test.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory LocalGeometry OneSidedCurvature

local notation "μ" => surfaceMeasure E3

private theorem band_moment_residual_scale {p R d s r B L : ℝ} (hd : 0 < d) (hs : 0 < s) (h : s ≤ B*(p/R)*d)
    (hb : |(p/R)^2 * r| ≤ L/d^2) :
    s^2*|r| ≤ B^2*L := by
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hb
  calc
    _ ≤ (B*(p/R)*d)^2*|r| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le h 2) (abs_nonneg _)
    _ = (B^2*d^2)*((p/R)^2*|r|) := by ring
    _ ≤ (B^2*d^2)*(L/d^2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

theorem band_moment_residual_physical {S V U K : Set E3} {R B L₁ L₂ : ℝ}
    {d E square mass q u f s : E3 → ℝ} (hR : 0 < R)
    (hv : MeasurableSet V) (hk : IsCompact K) (hsub : K ⊆ V)
    (hu : U ⊆ S) (hx : ∀ x ∈ U, 0 < ‖x‖ ∧ 0 < relativeCurvatureRadius S x)
    (hf : ContinuousOn f V) (hs : ContinuousOn s K) (hz : ∀ y ∈ V, f y ≠ 0 → y ∈ K)
    (hE : Measurable E) (ha : Measurable square) (hm : Measurable mass) (hb : Measurable u)
    (hq : ContinuousOn q S) :
    let X := fun y : E3 => R • y
    let D := relativeCurvatureRadius S
    let r := fun y => R^2 * d (X y) - (R/‖X y‖)^2 * square (X y) -
      mass (X y)*(R^2 * q (X y)) - (R/‖X y‖)^2 * u (X y)
    let w := fun y => R^2 * E (X y)
    MapsTo X K U → IntegrableOn d (X '' K) μ →
    (∀ᵐ x ∂(μ).restrict U,
      |‖x‖^2 * d x - square x - mass x*(‖x‖^2*q x) - u x| ≤ L₁/(D x)^2 ∧
      |‖x‖^2 * E x| ≤ L₂/(D x)^2) →
    (∀ y ∈ K, f y ≠ 0 → 0 < s y ∧ s y ≤ B*(‖X y‖/R)*D (X y)) →
    IntegrableOn (fun y => (f y/s y)^2) V μ →
      IntegrableOn (fun y => f y^2 * (|r y| + s y^2*|r y|^2)) V μ ∧
      IntegrableOn (fun y => f y^2 * (|w y| + s y^2*|w y|^2)) V μ ∧
      IntegrableOn (fun y => R^2*d (X y)) K μ ∧
      ∀ C : ℝ, AEMeasurable (fun y => f y^2 * (C + |r y|)) ((μ).restrict V) := by
  intro X D r w hX hd h hh hi
  have hc : Continuous X := continuous_id.const_smul R
  have hd' := (band_curl_scale_change (g := fun y => R^2*d (X y)) hR
    (show MapsTo X K (X '' K) from mapsTo_image _ _) (hk.image hc).measurableSet hd
    (fun _ he hn => (hn he).elim) (ae_of_all _ fun _ => rfl)).1
  have hq' : AEMeasurable (q ∘ X) ((μ).restrict K) := (hq.comp hc.continuousOn (fun _ he => hu (hX he))).aemeasurable hk.measurableSet
  have hp : Measurable (fun y => (R/‖X y‖)^2) :=
    (measurable_const.div hc.measurable.norm).pow_const _
  have hr : AEMeasurable r ((μ).restrict K) :=
    ((hd'.aestronglyMeasurable.aemeasurable.sub (hp.mul (ha.comp hc.measurable)).aemeasurable).sub
      ((hm.comp hc.measurable).aemeasurable.mul (aemeasurable_const.mul hq'))).sub
        (hp.mul (hb.comp hc.measurable)).aemeasurable
  have hw : Measurable w := measurable_const.mul (hE.comp hc.measurable)
  have he : ∀ᵐ y ∂(μ).restrict K, f y ≠ 0 → 0 < s y ∧
      s y^2*|r y| ≤ B^2*L₁ ∧ s y^2*|w y| ≤ B^2*L₂ := by
    filter_upwards [ae_restrict_mem hk.measurableSet,band_curl_scale_ae hR hX h] with y hy hy'
    intro hn
    obtain ⟨hy₀,hy₁⟩ := hx _ (hX hy)
    obtain ⟨hs₀,hs₁⟩ := hh _ hy hn
    refine ⟨hs₀,band_moment_residual_scale hy₁ hs₀ hs₁ ?_,
      band_moment_residual_scale hy₁ hs₀ hs₁ ?_⟩
    · refine le_trans (le_of_eq ?_) hy'.1
      apply congrArg abs
      unfold r
      field_simp
      rfl
    refine le_trans (le_of_eq ?_) hy'.2
    apply congrArg abs
    unfold w X
    field_simp
  have hn := band_moment_residual_integrable hv hk.measurableSet hsub hf hs hz hr
    (he.mono fun _ h h' => ⟨(h h').1,(h h').2.1⟩) hi
  have hn' := band_moment_residual_integrable hv hk.measurableSet hsub hf hs hz hw.aemeasurable
    (he.mono fun _ h h' => ⟨(h h').1,(h h').2.2⟩) hi
  exact ⟨hn.1,hn'.1,hd',hn.2⟩

end RemovableSingularityLean.Weights
