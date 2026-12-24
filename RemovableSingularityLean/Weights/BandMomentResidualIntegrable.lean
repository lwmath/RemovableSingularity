/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentArea
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability before summing the two residuals

§7. Only use the coarse pointwise constant on a
single window. The estimate after integration uses the mixed
and exceptional terms separately.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory LocalGeometry OneSidedCurvature

local notation "μ" => surfaceMeasure E3

theorem band_moment_residual_integrable {S K : Set E3} {s f r : E3 → ℝ} {L : ℝ}
    (hm : MeasurableSet S) (hk : MeasurableSet K) (hsub : K ⊆ S)
    (hf : ContinuousOn f S) (hs : ContinuousOn s K) (hz : ∀ x ∈ S, f x ≠ 0 → x ∈ K)
    (hr : AEMeasurable r ((μ).restrict K))
    (hb : ∀ᵐ x ∂(μ).restrict K, f x ≠ 0 → 0 < s x ∧ s x^2 * |r x| ≤ L)
    (hi : IntegrableOn (fun x => (f x/s x)^2) S μ) :
    IntegrableOn (fun x => f x^2 * (|r x| + s x^2*|r x|^2)) S μ ∧
      ∀ C : ℝ, AEMeasurable (fun x => f x^2 * (C + |r x|)) ((μ).restrict S) := by
  let G := fun x => f x^2 * (|r x| + s x^2*|r x|^2)
  have he {u : E3 → ℝ} (hu : AEMeasurable u ((μ).restrict K))
      (h : ∀ x, f x = 0 → u x = 0) : AEMeasurable u ((μ).restrict S) := by
    refine ((aemeasurable_indicator_iff hk).mpr hu).restrict.congr ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    by_cases h' : x ∈ K
    · exact indicator_of_mem h' _
    exact (indicator_of_notMem h' _).trans (h x (not_not.mp (mt (hz x hx) h'))).symm
  have ha : AEMeasurable (f ^ 2) ((μ).restrict K) := ((hf.mono hsub).pow 2).aemeasurable hk
  have hab : AEMeasurable (fun x => |r x|) ((μ).restrict K) := continuous_abs.measurable.comp_aemeasurable hr
  have hg : AEMeasurable G ((μ).restrict S) :=
    he (ha.mul (hab.add (((hs.pow 2).aemeasurable hk).mul (hab.pow_const 2))))
      (fun x h => by simp [G,h])
  refine ⟨?_,fun C => he (ha.mul (aemeasurable_const.add hab)) (fun x h => by simp [h])⟩
  refine (hi.const_mul (L+L^2)).mono' hg.aestronglyMeasurable ?_
  have hb' := (ae_restrict_iff' hk).mp hb
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hb'] with x hx h
  by_cases hn : f x = 0
  · simp [hn]
  obtain ⟨hp,hu⟩ := h (hz x hx hn) hn
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ = (s x^2 * |r x| + (s x^2 * |r x|)^2) * (f x/s x)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add hu (pow_le_pow_left₀ (by positivity) hu 2)) (sq_nonneg _)

end RemovableSingularityLean.Weights
