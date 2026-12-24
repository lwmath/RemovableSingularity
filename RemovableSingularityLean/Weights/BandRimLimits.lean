/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decay at the two cutoff scales

§6. Both decay rates follow with the fixed exponent
and the prescribed ratio of successive scales. The last estimate
uses the extra scale even for the final count.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real
open scoped Topology

theorem band_rim_limit {δ c η : ℝ} (hd : 0 < δ) (hη : 0 < η)
    (hc : c < (1/1000) * η / 8) :
    Tendsto (fun M => exp (c * (δ*M)) * bandCutoff (δ*M) ^ η) atTop (𝓝 0) := by
  have hh : 0 < (1/1000 * η - c) * δ := mul_pos (by linarith only [hη,hc]) hd
  refine (tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop hh)).congr ?_
  intro M
  rw [bandCutoff,← exp_mul,← exp_add]
  change exp (-(_ * M)) = _
  congr 1
  ring

theorem band_broken_limit {δ δ' c η : ℝ} (hd : 0 < δ) (hη : 0 < η)
    (hc : c < (1/1000) * η / 8) (hstep : δ' / δ ≤ 1 / 4) :
    Tendsto (fun M => exp (c * (δ*M)) *
      (bandCutoff (δ*M) / bandCutoff (δ'*M)) ^ (η/2)) atTop (𝓝 0) := by
  have hh : 0 < (1/1000 * (δ-δ') * (η/2) - c*δ) := by
    linarith only [mul_pos hd hη,mul_lt_mul_of_pos_right hc hd,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hstep) hη.le]
  refine (tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop hh)).congr ?_
  intro M
  rw [bandCutoff,bandCutoff,← exp_sub,← exp_mul,← exp_add]
  change exp (-(_ * M)) = _
  congr 1
  ring

end RemovableSingularityLean.Weights
