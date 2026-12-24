/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# Summing the dyadic distribution estimate

§4. On each layer use the smaller radius for the inverse
power and the larger radius for the distribution bound. The gap between
the exponents gives a convergent geometric series.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

theorem mass_dyadic_powers {p q a C : ℝ} (hp : 0 < p) (hpq : p < q) (ha : 0 < a)
    (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ (∑' n : ℕ, ENNReal.ofReal ((a / 2 ^ (n + 1)) ^ (-p)) *
      ENNReal.ofReal (C * (a / 2 ^ n) ^ q)) ≤ ENNReal.ofReal B := by
  let r := (2 : ℝ) ^ (p - q)
  let K := C * a ^ (q - p) * 2 ^ p
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hpq)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC (Real.rpow_nonneg ha.le _))
    (zero_le_one.trans (Real.one_lt_rpow one_lt_two hp).le)
  have hsum : Summable (fun n : ℕ => K * r ^ n) :=
    (summable_geometric_of_lt_one hr₀ hr).mul_left K
  have hpos (n : ℕ) : 0 ≤ K * r ^ n := mul_nonneg hK (pow_nonneg hr₀ n)
  refine ⟨∑' n : ℕ, K * r ^ n, tsum_nonneg hpos, ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg hpos hsum]
  refine le_of_eq (tsum_congr fun n => ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  dsimp only [K, r]
  rw [Real.rpow_neg (by positivity), Real.div_rpow ha.le (by positivity), inv_div,
    Real.div_rpow ha.le (by positivity), ← Real.rpow_pow_comm zero_le_two,
    ← Real.rpow_pow_comm zero_le_two, pow_succ, Real.rpow_sub ha, Real.rpow_sub zero_lt_two,
    div_pow]
  ring

end RemovableSingularityLean.OneSidedCurvature
