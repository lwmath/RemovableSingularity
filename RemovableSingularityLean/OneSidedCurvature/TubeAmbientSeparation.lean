/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ambient distance in units of the capped radius

§6. Allow a factor of two in the relaxed cutoff so that
the comparison can be used again with the two centers interchanged.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Real Filter

theorem tube_ambient_separation {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℝ in atTop, let J := δ * M
    ∀ {R σ : ℝ}, 0 < R → exp (-a * J) / 80 ≤ σ / R →
      C * sqrt (exp (-a * J) * exp (-b * J)) * R ≤ η * σ := by
  let w := (b - a) * δ / 2
  have hw : 0 < w := div_pos (mul_pos (sub_pos.mpr hab) hδ) (by norm_num)
  filter_upwards [eventually_ge_atTop (80 * C / η / w)] with M hM
  intro J R σ hR hcut
  have h := ((div_le_iff₀' hw).mp hM).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (w * M)))
  have hh : C / exp (w * M) ≤ η / 80 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith only [(div_le_iff₀' hη).mp h]
  have heq : sqrt (exp (-a * J) * exp (-b * J)) = exp (-a * J) / exp (w * M) := by
    rw [← exp_add,sqrt_eq_rpow,← exp_mul,← exp_sub]
    unfold J w
    congr 1
    ring
  rw [heq]
  calc
    _ = C / exp (w * M) * (exp (-a * J) * R) := by ring
    _ ≤ η / 80 * (exp (-a * J) * R) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = η * (exp (-a * J) / 80 * R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hR).mp hcut) hη.le

end RemovableSingularityLean.OneSidedCurvature
