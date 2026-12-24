/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of the two cutoff transitions

§3. On either transition the reciprocal radius is at
most twice the reciprocal reference scale. Bound the remaining
radial weight by its outer value on the inner annulus and by one
on the fixed outer annulus.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

private theorem growth_transition_cost {r R D v z s W : ℝ} (hR : 0 < R)
    (hr : R / 2 ≤ r) (hD : 0 ≤ D) (hv : 0 ≤ v) (hv' : v ≤ D / R)
    (hz : z ≤ 1) (hW : r ^ s ≤ W) :
    r ^ s * v ^ 2 + r ^ (s - 1) * z * v ≤ (D ^ 2 + 2 * D) * W / R ^ 2 := by
  have hp := (half_pos hR).trans_le hr
  have hdiv : z / r ≤ 2 / R := by
    apply (div_le_div_iff₀ hp hR).mpr
    exact (mul_le_of_le_one_left hR.le hz).trans (by linarith only [hr])
  rw [Real.rpow_sub_one hp.ne']
  calc
    _ = r ^ s * (v ^ 2 + z / r * v) := by ring
    _ ≤ r ^ s * ((D / R) ^ 2 + 2 / R * (D / R)) :=
      mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ hv hv' 2)
        (mul_le_mul hdiv hv' hv (div_nonneg zero_le_two hR.le))) (Real.rpow_nonneg hp.le s)
    _ ≤ W * ((D / R) ^ 2 + 2 / R * (D / R)) := mul_le_mul_of_nonneg_right hW (by positivity)
    _ = _ := by ring

theorem growth_cutoff_cost {r R D v z s : ℝ} (hR : 0 < R) (hr : R / 2 ≤ r)
    (hr' : r ≤ R) (hD : 0 ≤ D) (hv : 0 ≤ v) (hv' : v ≤ D / R)
    (hz : z ≤ 1) (hs : 0 ≤ s) :
    r ^ s * v ^ 2 + r ^ (s - 1) * z * v ≤ (D ^ 2 + 2 * D) * R ^ (s - 2) := by
  rw [Real.rpow_sub hR,Real.rpow_two,← mul_div_assoc]
  exact growth_transition_cost hR hr hD hv hv' hz
    (Real.rpow_le_rpow ((half_pos hR).le.trans hr) hr' hs)

theorem growth_outer_cost {r ρ D v z s : ℝ} (hρ : 0 < ρ) (hr : ρ < r)
    (hr' : r ≤ 1) (hD : 0 ≤ D) (hv : 0 ≤ v) (hv' : v ≤ D / (2 * ρ))
    (hz : z ≤ 1) (hs : 0 ≤ s) :
    r ^ s * v ^ 2 + r ^ (s - 1) * z * v ≤ (D ^ 2 + 2 * D) / ρ ^ 2 := by
  have hv'' : v ≤ D / ρ := hv'.trans
    (div_le_div_of_nonneg_left hD hρ (le_mul_of_one_le_left hρ.le one_le_two))
  simpa only [mul_one] using growth_transition_cost hρ ((half_lt_self hρ).trans hr).le
    hD hv hv'' hz (Real.rpow_le_one (hρ.trans hr).le hr' hs)

end RemovableSingularityLean.RemovalCriteria
