/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScalePolar
public import RemovableSingularityLean.Weights.BandMomentACL
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-!
# Convergence of radial derivatives on the polar domain

§7. Pull the approximants back by a selected cell map.
The positive inner radius gives a comparison of measures. The radial
field has unit length and hence only an L² bound on each derivative
is needed for the L¹ slice argument.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry
open scoped Topology ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3


variable {I : Set Q} {X W : Q → E3} {S : Set E3} {G : E3 → E3} {C : ℝ≥0∞}
local notation "ν" => volume.restrict I

private theorem band_curl_scale_inner (hm : MeasurableSet I)
    (hx : ContinuousOn X I) (hw : ContinuousOn W I) (hw' : ∀ q ∈ I, ‖W q‖ = 1)
    (hc : C ≠ ⊤) (hle : Measure.map X ν ≤ C • (μ).restrict S)
    (hg : MemLp G 2 ((μ).restrict S)) :
    MemLp (fun q => ⟪G (X q),W q⟫) 2 ν ∧
    eLpNorm (fun q => ⟪G (X q),W q⟫) 2 ν ≤
      C ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm G 2 ((μ).restrict S) := by
  have ha : AEMeasurable X ν := hx.aemeasurable hm
  have hu := (hg.smul_measure hc).mono_measure hle
  have hv := hu.comp_of_map ha
  have h : ∀ᵐ q ∂ν, ‖⟪G (X q),W q⟫‖ ≤ ‖(G ∘ X) q‖ := by
    filter_upwards [ae_restrict_mem hm] with q hq
    simpa only [hw' q hq,mul_one,Function.comp_apply] using norm_inner_le_norm (𝕜 := ℝ) (G (X q)) (W q)
  refine ⟨hv.mono (hv.aestronglyMeasurable.inner (hw.aestronglyMeasurable hm)) h,
    (eLpNorm_mono_ae (hv.aestronglyMeasurable.inner (hw.aestronglyMeasurable hm)) h).trans ?_⟩
  rw [← eLpNorm_map_measure hu.aestronglyMeasurable ha]
  exact eLpNorm_le_of_measure_le_smul hle

theorem band_curl_scale_pull (hm : MeasurableSet I) (hi : volume I < ⊤)
    (hx : ContinuousOn X I) (hw : ContinuousOn W I) (hw' : ∀ q ∈ I, ‖W q‖ = 1)
    (hc : C ≠ ⊤) (hle : Measure.map X ν ≤ C • (μ).restrict S)
    {F : ℕ → E3 → E3} (hf : ∀ n, MemLp (F n) 2 ((μ).restrict S))
    (hg : MemLp G 2 ((μ).restrict S))
    (ht : Tendsto (fun n => eLpNorm (F n - G) 2 ((μ).restrict S)) atTop (𝓝 0)) :
    let V := fun n => I.indicator (fun q => ⟪F n (X q),W q⟫)
    let H := I.indicator (fun q => ⟪G (X q),W q⟫)
    Integrable H (volume.prod volume) ∧ (∀ n, Integrable (V n) (volume.prod volume)) ∧
      Tendsto (fun n => eLpNorm (V n - H) 1 (volume.prod volume)) atTop (𝓝 0) := by
  intro V H
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hi⟩
  have hv {L} (h : MemLp L 2 ((μ).restrict S)) :=
    band_curl_scale_inner hm hx hw hw' hc hle h
  have hl := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.rpow_ne_top_of_nonneg
    (ENNReal.toReal_nonneg (a := 1 / (2 : ℝ≥0∞))) hc))
  rw [mul_zero] at hl
  let α : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal
  have hα : (ν) univ ^ α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num [α])
    (measure_ne_top _ _)
  have hl' := ENNReal.Tendsto.mul_const hl (Or.inr hα)
  rw [zero_mul] at hl'
  rw [← Measure.volume_eq_prod]
  refine ⟨(integrable_indicator_iff hm).mpr ((hv hg).1.integrable (by norm_num)),
    fun n => (integrable_indicator_iff hm).mpr ((hv (hf n)).1.integrable (by norm_num)),?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl' (fun _ => zero_le) ?_
  intro n
  let W₀ := fun q => ⟪(F n - G) (X q),W q⟫
  have he : V n - H = I.indicator W₀ := by
    funext q
    by_cases h : q ∈ I <;> simp [V,H,W₀,h,inner_sub_left]
  dsimp only
  rw [he,eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
  have hv' := hv ((hf n).sub hg)
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    hv'.1.aestronglyMeasurable).trans (mul_le_mul_left hv'.2 _)

end RemovableSingularityLean.Weights
