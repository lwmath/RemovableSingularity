/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMovingPath
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# The increment of the three terms of the normalized gradient recursion
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

open Finset
variable {s : Finset ℝ} {a m k : ℝ → ℝ} {θ J L T : ℝ}

theorem band_rec_increment {V V' H H' A A' R R' : E3} {K K' c ρ : ℝ}
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hH : ‖H - H'‖ ≤ ρ) (hA : ‖A - A'‖ ≤ ρ)
    (hR : ‖K • R - K' • R'‖ ≤ ρ) :
    ‖(V - c • H + (c*θ) • A + (c*θ*K) • R) -
      (V' - c • H' + (c*θ) • A' + (c*θ*K') • R')‖ ≤ ‖V - V'‖ + 3*c*ρ := by
  have he : (V - c • H + (c*θ) • A + (c*θ*K) • R) -
      (V' - c • H' + (c*θ) • A' + (c*θ*K') • R') =
      V - V' + (-(c • (H-H')) + (c*θ) • (A-A') + (c*θ) • (K • R - K' • R')) := by
    module
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_neg,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg hc,
    Real.norm_of_nonneg (mul_nonneg hc hθ)]
  have he' : c*θ ≤ c := mul_le_of_le_one_right hc hθ'
  have ha := mul_le_mul he' hA (norm_nonneg _) hc
  have hr := mul_le_mul he' hR (norm_nonneg _) hc
  linarith only [mul_le_mul_of_nonneg_left hH hc,ha,hr]

end RemovableSingularityLean.Weights
