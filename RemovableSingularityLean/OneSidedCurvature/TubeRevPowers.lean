/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic powers for the reverse estimate

§4. The last admitted scale controls the geometric sum with
a constant uniform in the exponent. The half-open bands assign a
height at an endpoint to the preceding scale.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

theorem tube_rev_powers {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a H : ℝ}, q ∈ Set.Icc p (p + 3) → 0 < a → 0 < H →
      ∀ N : ℕ, (∑ j ∈ Finset.range N,
        if H < 4 * (a / 2 ^ j) then (a / 2 ^ j) ^ (-q) else 0) ≤ C * H ^ (-q) := by
  let r := (2 : ℝ) ^ (-p)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr' := sub_pos.mpr hr
  refine ⟨4 ^ (p + 3) / (1 - r),by positivity,?_⟩
  intro q a H hq ha hH N
  let t := fun j : ℕ => a / 2 ^ j
  have ht (j) : 0 < t j := div_pos ha (pow_pos two_pos _)
  have hprefix (n : ℕ) :
      (1 - r) * (∑ j ∈ Finset.range (n + 1), t j ^ (-q)) ≤ t n ^ (-q) := by
    induction n with
    | zero =>
      rw [Finset.sum_range_one]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (ht _).le _) (sub_le_self _ hr₀)
    | succ n ih =>
      have he : t n = 2 * t (n + 1) := by
        unfold t
        rw [pow_succ]
        ring
      have hnext : t n ^ (-q) ≤ r * t (n + 1) ^ (-q) := by
        rw [he, Real.mul_rpow zero_le_two (ht _).le]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hq.1))
          (Real.rpow_nonneg (ht _).le _)
      rw [Finset.sum_range_succ, mul_add]
      exact (add_le_add (ih.trans hnext) le_rfl).trans_eq (by ring)
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    positivity
  | succ n ih =>
    by_cases h : H < 4 * t n
    · have hlast := Real.rpow_le_rpow_of_nonpos (div_pos hH (by norm_num : (0 : ℝ) < 4))
        ((div_lt_iff₀' (by norm_num : (0 : ℝ) < 4)).mpr h).le
        (neg_nonpos.mpr (hp.le.trans hq.1))
      rw [Real.div_rpow hH.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        div_inv_eq_mul, mul_comm] at hlast
      rw [div_mul_eq_mul_div, le_div_iff₀' hr']
      refine le_trans ?_ ((hprefix n).trans (hlast.trans ?_))
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hr'.le
        split
        · exact le_rfl
        exact Real.rpow_nonneg (ht _).le _
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hq.2)
        (Real.rpow_nonneg hH.le _)
    rw [Finset.sum_range_succ, ite_eq_right h, add_zero]
    exact ih

theorem tube_rev_band {a H : ℝ} {N : ℕ} (ha : 0 < a) (hh : H < a)
    (hN : a / 2 ^ N ≤ H) :
    ∃ j ∈ Finset.range N, H < a / 2 ^ j ∧ (a / 2 ^ j) / 2 ≤ H := by
  have hex : ∃ n : ℕ, 0 < a / 2 ^ n ∧ a / 2 ^ n ≤ H := ⟨N,by positivity,hN⟩
  have hm := Nat.find_min' hex ⟨by positivity,hN⟩
  have h := (Nat.find_spec hex).2
  have hne : Nat.find hex ≠ 0 := by
    intro he
    rw [he,pow_zero,div_one] at h
    exact hh.not_ge h
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hlt : j < Nat.find hex := hj.symm ▸ Nat.lt_succ_self j
  refine ⟨j,Finset.mem_range.mpr (hlt.trans_le hm),lt_of_not_ge (fun h' =>
    Nat.find_min hex hlt ⟨by positivity,h'⟩),?_⟩
  rw [hj,pow_succ,← div_div] at h
  exact h

end RemovableSingularityLean.OneSidedCurvature
