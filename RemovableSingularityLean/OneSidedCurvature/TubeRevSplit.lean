/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRevPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting the weighted fourth power by height and tilt

§4. Small tilt gives the absorbable term. Above the starting
height the bounded tilt leaves an inverse cubic margin cost. The
remaining points belong to a dyadic band where the squared tilt
enters the low-height estimate.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

theorem tube_rev_split {p η δ c ℓ H f : ℝ} {N : ℕ} (hp : 0 < p) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hd : δ ∈ Ioc (0 : ℝ) 1) (hc : c ∈ Ioc (0 : ℝ) 1) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1)
    (hH : 0 < H) (hf : f ∈ Icc (0 : ℝ) 1) (hN : c * ℓ / 2 ^ N ≤ H) :
    let t := fun j : ℕ => c * ℓ / 2 ^ j
    H ^ (-(p + η) - 2) * f ^ 4 ≤
      δ * (H ^ (-p) * (f / H) ^ (2 + η)) + 1 / c ^ 3 / ℓ ^ 3 * H ^ (-p) +
      (2 : ℝ) ^ (p + 3) * ∑ j ∈ Finset.range N, t j ^ (-(p + η)) *
        (if H < 2 * t j ∧ δ ≤ f then f ^ 2 / t j ^ 2 else 0) := by
  intro t
  have hc' := hc.1
  have hℓ' := hℓ.1
  have hf' := hf.1
  have hd' := hd.1
  have ha := mul_pos hc' hℓ'
  have ht (j) : 0 < t j := div_pos ha (pow_pos two_pos _)
  let B := fun j => t j ^ (-(p + η)) * (if H < 2 * t j ∧ δ ≤ f then f ^ 2 / t j ^ 2 else 0)
  have hB (j) (_ : j ∈ Finset.range N) : 0 ≤ B j := by
    refine mul_nonneg (Real.rpow_nonneg (ht j).le _) ?_
    split <;> positivity
  have hsum := Finset.sum_nonneg hB
  have htail := mul_nonneg (Real.rpow_nonneg zero_le_two (p + 3)) hsum
  rcases le_total f δ with hsmall | hlarge
  · have hpow : f ^ 3 ≤ f ^ (2 + η) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' hf.1 hf.2 (by linarith only [hη.1])
        (by norm_num; linarith only [hη.2])
    have hfour : f ^ 4 ≤ δ * f ^ (2 + η) := by
      rw [show f ^ 4 = f * f ^ 3 by ring]
      exact mul_le_mul hsmall hpow (by positivity) hd'.le
    refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right htail))
    refine (mul_le_mul_of_nonneg_left hfour (by positivity : 0 ≤ H ^ (-(p + η) - 2))).trans_eq ?_
    rw [show -(p + η) - 2 = -p + -(2 + η) by ring, Real.rpow_add hH,
      Real.rpow_neg hH.le (2 + η), Real.div_rpow hf.1 hH.le]
    ring
  rcases le_or_gt (c * ℓ) H with hhigh | hlow
  · have hpow : H ^ (-(2 + η)) ≤ 1 / c ^ 3 / ℓ ^ 3 := by
      have h := Real.rpow_le_rpow_of_nonpos ha hhigh (by linarith only [hη.1] : -(2 + η) ≤ 0)
      have ha' := (mul_le_of_le_one_left hℓ'.le hc.2).trans hℓ.2
      refine (h.trans (Real.rpow_le_rpow_of_exponent_ge ha ha'
        (by linarith only [hη.2] : -(3 : ℝ) ≤ -(2 + η)))).trans_eq ?_
      rw [Real.rpow_neg ha.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast,mul_pow]
      ring
    refine le_trans ?_ ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right htail))
    rw [show -(p + η) - 2 = -(2 + η) + -p by ring,Real.rpow_add hH]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hf.1 hf.2)).trans
      (mul_le_mul_of_nonneg_right hpow (by positivity))
  obtain ⟨j,hj,hlo,hhi⟩ := tube_rev_band ha hlow hN
  have hj' := ht j
  have hfour : f ^ 4 ≤ f ^ 2 := pow_le_pow_of_le_one hf.1 hf.2 (by norm_num)
  have hpow := Real.rpow_le_rpow_of_nonpos (half_pos hj') hhi
    (by linarith only [hp,hη.1] : -(p + η) - 2 ≤ 0)
  have hscale : (t j / 2) ^ (-(p + η) - 2) = 2 ^ (p + η + 2) * (t j ^ (-(p + η)) / t j ^ 2) := by
    rw [Real.div_rpow hj'.le zero_le_two, Real.rpow_sub hj', Real.rpow_two,
      show -(p + η) - 2 = -(p + η + 2) by ring, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum hB hj) (by positivity))
  have hband : H < 2 * t j ∧ δ ≤ f := ⟨hlo.trans (by linarith only [hj']),hlarge⟩
  unfold B
  rw [ite_eq_left hband]
  refine (mul_le_mul hpow hfour (by positivity) (by positivity)).trans ?_
  rw [hscale, mul_assoc]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hη.2]))
    (le_of_eq (by ring)) (by positivity) (by positivity)

end RemovableSingularityLean.OneSidedCurvature
