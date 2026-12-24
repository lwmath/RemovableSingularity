/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Number of contracting slab steps

§4. Fix a multiple of the square root of the slab width as
the step size. The integer part of half the available length in
these units leaves room for one more step and gives strict
exponential decay.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

theorem tube_slab_steps {C d L : ℝ} (hC : 0 < C) (hd : 0 < d) (hL : 0 < L) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ ε ∈ Ioc (0 : ℝ) a, ∃ t : ℝ, ∃ n : ℕ,
      t ∈ Ioc (0 : ℝ) d ∧ ε ≤ t ∧ ((n : ℝ) + 1) * t ≤ L ∧
      C * ε ^ 2 / t ^ 4 ≤ 1 / 2 ∧ (1 / 2 : ℝ) ^ n * Real.exp (c / Real.sqrt ε) < 1 := by
  let A := 2 * C + 1
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  have hA' := zero_lt_one.trans_le hA
  have hlog := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
  refine ⟨L / 4 / A * Real.log 2,(min 1 (min (d / A) (L / 4 / A))) ^ 2,
    by positivity,by positivity,?_⟩
  intro ε hε
  have hs := Real.sqrt_pos.mpr hε.1
  have hm := Real.sqrt_le_iff.mpr ⟨by positivity,hε.2⟩
  rw [le_min_iff,le_min_iff] at hm
  let t := A * Real.sqrt ε
  have ht : 0 < t := mul_pos hA' hs
  have htL : t ≤ L / 4 := (le_div_iff₀' hA').mp hm.2.2
  let n := ⌊L / 2 / t⌋₊
  have hn : (n : ℝ) * t ≤ L / 2 := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hn' : L / 2 < ((n : ℝ) + 1) * t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  refine ⟨t,n,⟨ht,(le_div_iff₀' hA').mp hm.2.1⟩,?_,by linarith only [hn,htL,hL],?_,?_⟩
  · exact (Real.mul_self_sqrt hε.1.le).symm.trans_le
      (mul_le_mul_of_nonneg_right (hm.1.trans hA) hs.le)
  · have hscale : 2 * C ≤ A ^ 4 := (le_add_of_nonneg_right zero_le_one).trans
      ((pow_one A).symm.trans_le (pow_le_pow_right₀ hA (by decide)))
    have he : t ^ 4 = A ^ 4 * ε ^ 2 := by
      unfold t
      rw [mul_pow,show (4 : ℕ) = 2 * 2 by decide,pow_mul,pow_mul,Real.sq_sqrt hε.1.le]
    rw [div_le_iff₀ (pow_pos ht _),he]
    linarith only [mul_le_mul_of_nonneg_right hscale (sq_nonneg ε)]
  have hstep : L / 4 < (n : ℝ) * t := by linarith only [htL,hn']
  have hdecay : L / 4 / A * Real.log 2 / Real.sqrt ε < (n : ℝ) * Real.log 2 := by
    have hu : L / 4 / A < (n : ℝ) * Real.sqrt ε := by
      rw [div_lt_iff₀ hA',mul_right_comm,mul_assoc]
      exact hstep
    rw [div_lt_iff₀ hs,mul_right_comm (n : ℝ)]
    exact mul_lt_mul_of_pos_right hu hlog
  rw [show (1 / 2 : ℝ) = Real.exp (-(Real.log 2)) by
    rw [Real.exp_neg,Real.exp_log zero_lt_two,one_div],
    ← Real.exp_nat_mul,← Real.exp_add,Real.exp_lt_one_iff]
  linarith only [hdecay]

end RemovableSingularityLean.OneSidedCurvature
