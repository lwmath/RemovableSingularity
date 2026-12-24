/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopping the iteration of the radial exponent

§6. Stop at the first crossing of the terminal
exponent. The total coefficient of the logarithmic gap gradients
is exactly the loss of radial exponent.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real
open scoped Topology

@[expose] noncomputable def bandExponent (α c : ℝ) (i : ℕ) : ℝ := α * (1 - c) ^ i

theorem band_exponent_step (α c : ℝ) (i : ℕ) :
    bandExponent α c (i+1) = (1 - c) * bandExponent α c i := by
  unfold bandExponent
  rw [pow_succ]
  ring

theorem band_exponent_sum (α c : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, c * bandExponent α c i) = α - bandExponent α c N := by
  induction N with
  | zero => simp [bandExponent]
  | succ N ih => rw [Finset.sum_range_succ,ih,band_exponent_step]; ring

theorem band_stop {α c ϑ : ℝ} (hϑ : 0 < ϑ) (ha : ϑ < α) (hc : 0 < c) (hu : c ≤ 1 / 6) :
    ∃ N : ℕ, 0 < N ∧ (∀ i < N, ϑ < bandExponent α c i) ∧
      ϑ / 2 ≤ bandExponent α c N ∧ bandExponent α c N ≤ ϑ ∧
      N * c ≤ log (2 * α / ϑ) ∧
      (∑ i ∈ Finset.range N, c * bandExponent α c i) = α - bandExponent α c N := by
  have ha' := hϑ.trans ha
  have hh : 0 < 1 - c := by linarith only [hu]
  have hex : ∃ n : ℕ, bandExponent α c n ≤ ϑ := by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hϑ ha') (sub_lt_self 1 hc)
    exact ⟨n,by rw [bandExponent,mul_comm];exact ((lt_div_iff₀ ha').mp hn).le⟩
  classical
  let N := Nat.find hex
  have hN : bandExponent α c N ≤ ϑ := Nat.find_spec hex
  have hmin (i : ℕ) (hi : i < N) : ϑ < bandExponent α c i :=
    lt_of_not_ge (Nat.find_min hex hi)
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,bandExponent,pow_zero,mul_one] at hN
    exact ha.not_ge hN
  have hlo : ϑ / 2 ≤ bandExponent α c N := by
    have H := mul_lt_mul_of_pos_left (hmin (N-1) (by omega)) hh
    rw [← band_exponent_step,Nat.sub_add_cancel hn] at H
    nlinarith only [H,hϑ,hu]
  refine ⟨N,hn,hmin,hlo,hN,?_,band_exponent_sum _ _ _⟩
  have hlog := log_le_log (half_pos hϑ) hlo
  rw [bandExponent,log_mul ha'.ne' (pow_pos hh _).ne',log_pow,log_div hϑ.ne' two_ne_zero] at hlog
  rw [log_div (mul_pos zero_lt_two ha').ne' hϑ.ne',log_mul two_ne_zero ha'.ne']
  linarith only [hlog,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hh) (Nat.cast_nonneg (α := ℝ) N)]

end RemovableSingularityLean.Weights
