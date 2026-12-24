/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The dimensionless radius in the punctured chart

§6. Use the original intrinsic distance, including
between different components. On each annulus a small value of
the relative radius forces a small value at the fixed lower cap.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

/-- The paper's d = d₀/r with the original variable cap r/100. -/
@[expose] noncomputable def relativeCurvatureRadius (S : Set E3) (x : E3) : ℝ :=
  cappedRadius S (‖x‖ / 100) x / ‖x‖

theorem mass_annulus_radius {S : Set E3} {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    {x ∈ S ∩ {y : E3 | R ≤ ‖y‖ ∧ ‖y‖ ≤ 2*R} | relativeCurvatureRadius S x < t} ⊆
      {x ∈ S ∩ {y : E3 | R ≤ ‖y‖ ∧ ‖y‖ ≤ 2*R} | cappedRadius S (R / 100) x < 2*R*t} := by
  rintro x ⟨hx,hr⟩
  have hn : 0 < ‖x‖ := hR.trans_le hx.2.1
  have hc : cappedRadius S (R/100) x ≤ cappedRadius S (‖x‖ / 100) x := by
    apply ENNReal.toReal_mono
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
    exact min_le_min (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hx.2.1
      (by norm_num : (0:ℝ) ≤ 100))) le_rfl
  refine ⟨hx,hc.trans_lt (((div_lt_iff₀ hn).mp hr).trans_le ?_)⟩
  rw [mul_comm t]
  exact mul_le_mul_of_nonneg_right hx.2.2 ht.le

end RemovableSingularityLean.OneSidedCurvature
