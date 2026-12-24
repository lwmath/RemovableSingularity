/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandUniformRunning
import RemovableSingularityLean.Weights.BandUniformCrossing
import RemovableSingularityLean.OrderedLine.WeightComparison

/-!
# A uniform perturbation bound for the running integral

§6. Compare the capped crossing times before integration in
the threshold variable. The factor θ in the running integral cancels
the factor 1 / θ in the logarithmic crossing estimate.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset MeasureTheory Real OrderedLine

theorem band_uniform {s : Finset ℝ} {a a' m m' k : ℝ → ℝ} {i θ δ T L J : ℝ}
    (hi : i ∈ s) (ha : Set.InjOn a s) (ha' : Set.InjOn a' s) (h0 : a i = 0) (h0' : a' i = 0)
    (hside : ∀ y ∈ s, y ≠ i → (0 < a y ↔ 0 < a' y))
    (hm : ∀ y ∈ s, 0 < m y) (hm' : ∀ y ∈ s, 0 < m' y)
    (hmass : ∀ y ∈ s, |log (m y) - log (m' y)| ≤ δ)
    (hdist : ∀ y ∈ s, y ≠ i → |log |a y| - log (|a' y|)| ≤ δ / θ)
    (hθ : 0 < θ) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (u : Bias) :
    |bandRunning k θ s (fun y => entryTime 0 (a y) u) m T -
      bandRunning k θ s (fun y => entryTime 0 (a' y) u) m' T| ≤ δ := by
  obtain ⟨w, he, hw⟩ := band_uniform_labels ha hm
  obtain ⟨w', he', hw'⟩ := band_uniform_labels ha' hm'
  have hc : 0 ∈ s.image a := mem_image.mpr ⟨i, hi, h0⟩
  have hc' : 0 ∈ s.image a' := mem_image.mpr ⟨i, hi, h0'⟩
  obtain ⟨hG, hr⟩ := band_uniform_running ha hc he hw hθ hT hk hs hone u
  obtain ⟨hG', hr'⟩ := band_uniform_running ha' hc' he' hw' hθ hT hk hs hone u
  have hcross := band_uniform_crossing hi ha ha' h0 h0' hside hw hw'
    (fun y hy => by rw [he y hy, he' y hy]; exact hmass y hy) hdist hθ u
  have hki : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  rw [hr, hr', ← mul_sub, sub_sub_sub_cancel_right, ← integral_sub hG hG', ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono ((hG.sub hG').const_mul θ).abs (hki.mul_const δ) ?_).trans_eq ?_)
  · intro v
    have hcapped := (log_capLength_contraction (WithTop.coe_pos.mpr hT)
      (firstCrossing_pos hw hc hθ u v) (firstCrossing_pos hw' hc' hθ u v)).trans (hcross v)
    dsimp only [Pi.sub_apply]
    rw [← mul_sub, mul_left_comm, abs_mul, abs_mul, abs_of_nonneg (hk₀ v), abs_of_pos hθ]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hcapped hθ.le).trans ?_) (hk₀ v)
    rw [mul_div_cancel₀ _ hθ.ne']
  · rw [integral_mul_const, hone, one_mul]

end RemovableSingularityLean.Weights
