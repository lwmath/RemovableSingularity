/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Dyadic intervals for the unweighted radius estimate

§4. The tail estimate counts radii strictly below a threshold.
Choose the first threshold at or below the given radius and use the preceding
one for the tail, so equality at a dyadic endpoint is included.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

/-- A radius below the initial scale belongs to a strict dyadic tail, and its inverse
power is bounded by the value at the next threshold. -/
theorem mass_dyadic_band {a x p : ℝ} (ha : 0 < a) (hx : 0 < x) (hp : 0 < p) (h : x < a) :
    ∃ n : ℕ, x < a / 2 ^ n ∧ x ^ (-p) ≤ (a / 2 ^ (n + 1)) ^ (-p) := by
  have hex : ∃ n : ℕ, a / 2 ^ n ≤ x := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a / x) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, (div_le_iff₀ (pow_pos two_pos n)).mpr ((div_le_iff₀' hx).mp hn.le)⟩
  have hn := Nat.find_spec hex
  have hn₀ : Nat.find hex ≠ 0 := by
    intro he
    rw [he, pow_zero, div_one] at hn
    exact h.not_ge hn
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  have hlt : n < Nat.find hex := he.symm ▸ Nat.lt_succ_self n
  rw [he] at hn
  exact ⟨n, lt_of_not_ge (Nat.find_min hex hlt),
    Real.rpow_le_rpow_of_nonpos (div_pos ha (pow_pos two_pos _)) hn (neg_nonpos.mpr hp.le)⟩

end RemovableSingularityLean.OneSidedCurvature
