/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandJumpNorm
public import RemovableSingularityLean.Weights.BandMeanError

/-!
# Change of the boundary average when the fields move

§6. No bound at the central label is needed for the
height gradient.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

open Finset
variable {s : Finset ℝ} {a m k : ℝ → ℝ} {θ J L T : ℝ}

theorem band_drop_error (hk : Continuous k) (hi : Integrable k)
    (hs : Function.support k ⊆ Iic L) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hn : ∀ v, 0 ≤ k v) (hm : ∀ y ∈ s, 0 < m y) (hz : 0 ∈ s)
    (ha : Set.InjOn a s) (h0 : a 0 = 0)
    {Y Z : ℝ → E3} {C : ℝ} (hC : 0 ≤ C) (hy : ∀ y ∈ s, y ≠ 0 → ‖Y y - Z y‖ ≤ C) :
    ‖(∫ u, bandA k θ s 0 a m T Y u ∂biasMeasure) -
      (∫ u, bandA k θ s 0 a m T Z u ∂biasMeasure)‖ ≤ C := by
  have hI := band_coeff_integrable hk hi hs hone hθ ht hn hm hz ha h0 (E := E3)
  have he (u : Bias) : bandA k θ s 0 a m T Y u - bandA k θ s 0 a m T Z u =
      bandA k θ s 0 a m T (fun y => Y y - Z y) u := by
    simp only [bandA,bandBoundary,smul_sub,sum_sub_distrib]
  rw [← integral_sub (hI Y).2 (hI Z).2,integral_congr_ae (Filter.Eventually.of_forall he)]
  exact (band_jump_norm hk hi hs hone hθ ht hn hm hz ha h0 (Y := fun y => Y y - Z y) hC hy).1

end RemovableSingularityLean.Weights
