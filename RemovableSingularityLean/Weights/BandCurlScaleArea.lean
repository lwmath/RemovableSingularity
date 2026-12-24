/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulusGradient
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
import RemovableSingularityLean.LocalGeometry.ChartDilation
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Dilation of the two weak equations

§7. The two derivative factors absorb the
area change. The fiber Hessian and the tangent projection do not
depend on the signs chosen for the normals on the two surfaces.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "μ" => surfaceMeasure E3
local notation "Ω" => (Set.preimage (fun z : E3 => ‖z‖) (Ioo (1/64:ℝ) (1/4)))

variable {S : Set E3} {R : ℝ}
local notation "X" => (fun y : E3 => R • y)
local notation "V" => (Set.preimage X S ⊓ Ω)

private theorem band_curl_scale_measure (hR : 0 < R) (A : Set E3) :
    (μ).restrict (X '' A) =
      ENNReal.ofReal (R^2) • Measure.map X ((μ).restrict A) := by
  ext B hB
  have hm : Measurable X := (continuous_id.const_smul R).measurable
  rw [Measure.restrict_apply hB,smul_apply,Measure.map_apply hm hB,
    Measure.restrict_apply (hm hB),← Set.image_preimage_inter]
  simpa only [zero_add,smul_eq_mul] using surfaceMeasure_chart_dilation 0 hR (X ⁻¹' B ∩ A)

theorem band_curl_scale_ae (hR : 0 < R) {A B : Set E3} (h : MapsTo X A B)
    {p : E3 → Prop} (hp : ∀ᵐ x ∂(μ).restrict B, p x) :
    ∀ᵐ y ∂(μ).restrict A, p (X y) := by
  have he : MeasurableEmbedding X := (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding
  have ha := ae_restrict_of_ae_restrict_of_subset h.image_subset hp
  rw [band_curl_scale_measure hR,Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hR)),he.ae_map_iff] at ha
  exact ha

theorem band_curl_scale_change (hR : 0 < R) {A B : Set E3} (h : MapsTo X A B)
    (hm : MeasurableSet B) {f g : E3 → ℝ} (hi : IntegrableOn f B μ)
    (hz : ∀ x ∈ B, x ∉ X '' A → f x = 0)
    (he : ∀ᵐ y ∂(μ).restrict A, g y = R^2 * f (X y)) :
    IntegrableOn g A μ ∧ (∫ y in A, g y ∂μ) = ∫ x in B, f x ∂μ := by
  have hx : MeasurableEmbedding X := (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding
  have hi' := hi.mono_set h.image_subset
  rw [IntegrableOn,band_curl_scale_measure hR,integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hR)) ENNReal.ofReal_ne_top,
    hx.integrable_map_iff] at hi'
  refine ⟨(hi'.const_mul (R^2)).congr (he.mono fun _ h' => h'.symm),?_⟩
  have hsub : (∫ x in B, f x ∂μ) = ∫ x in X '' A, f x ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm h.image_subset
      (fun x hx => hz x hx.1 hx.2)
  rw [hsub,band_curl_scale_measure hR,integral_smul_measure,hx.integral_map,
    ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,integral_congr_ae he,integral_const_mul]

theorem band_curl_scale_gradient (hs : embedded_surface S) (hR : 0 < R)
    (hv : embedded_surface V) {y : E3} (hy : y ∈ V) :
    let x := R • y
    let m := gapBaseNormal V y y
    let n := gapBaseNormal S x x
    (m = n ∨ m = -n) ∧
    (∀ f : E3 → ℝ, DifferentiableWithinAt ℝ f S x →
      gapBaseGradient V (fun z => f (R • z)) y = R • gapBaseGradient S f x) ∧
    ∀ F : E3 → E3 → ℝ, (∀ z (t : ℝ), F x (t • z) = |t| * F x z) →
      let J := fun z : E3 => F ((0:E3) + R • z)
      joP J (y,m) = joP F (x,n) ∧ fluxIntrinsicTensor J V y = fluxIntrinsicTensor F S x := by
  intro x m n
  have ho : IsOpen Ω :=
    isOpen_Ioo.preimage continuous_norm
  have hc : ContinuousWithinAt (fun z : E3 => R⁻¹ • z) S x :=
    (continuous_id.const_smul R⁻¹).continuousWithinAt
  have hh : R⁻¹ • x ∈ Ω := by rw [show R⁻¹ • x = y from inv_smul_smul₀ hR.ne' _]; exact hy.2
  have hg : ∀ᶠ z in 𝓝[S] x, R⁻¹ • z ∈ V := by
    filter_upwards [self_mem_nhdsWithin,hc.eventually (ho.mem_nhds hh)] with z hz hz'
    exact ⟨by change R • R⁻¹ • z ∈ S; rwa [smul_inv_smul₀ hR.ne'],hz'⟩
  obtain ⟨hn,hg'⟩ := band_moment_annulus_gradient hs hv hR hy
    (lt_trans (by norm_num : (0:ℝ) < 1/64) hy.2.1) (fun _ h => h.1) hg
  refine ⟨hn,hg',?_⟩
  intro F hf J
  have he : joP J (y,m) = joP F (x,n) := by
    change fderiv ℝ (fderiv ℝ (J y)) m = _
    rw [show J y = F x by simp only [J,x,zero_add]]
    change m = n ∨ m = -n at hn
    rcases hn with h|h
    · rw [h]; rfl
    rw [h]
    exact tube_hessian_even hf _
  refine ⟨he,?_⟩
  funext v
  change (InnerProductSpace.toDual ℝ E3).symm (joP J (y,m) v) =
    (InnerProductSpace.toDual ℝ E3).symm (joP F (x,n) v)
  rw [he]

end RemovableSingularityLean.Weights
