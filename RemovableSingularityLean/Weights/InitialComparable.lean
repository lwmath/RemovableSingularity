/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The initial kernel on an enlarged annulus

§6. Compare with a single positive number for the whole
annulus. The two comparison factors are independent of all scales
and of the positive parameters α and ε bounded by one.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

theorem initial_wide_log {x : E3} {j : ℕ} (hx : x ∈ initialWide j) :
    0 < ‖x‖ ∧ |logRadius x - initialScale j| ≤ 3 := by
  let R := growthRadius j
  have hr : 0 < R := exp_pos _
  have hn : 0 < ‖x‖ := lt_trans (by positivity : 0 < R / 2 / 4) hx.1
  have hu := log_le_log hn (show ‖x‖ ≤ R * 2 by linarith only [hx.2])
  have hl := log_le_log (by positivity : 0 < R / 2 / 2 / 2)
    (show R / 2 / 2 / 2 ≤ ‖x‖ by linarith only [hx.1])
  have he : log R = -initialScale j := log_exp _
  rw [log_mul hr.ne' two_ne_zero, he] at hu
  rw [log_div (by positivity) two_ne_zero,log_div (by positivity) two_ne_zero,
    log_div hr.ne' two_ne_zero,he] at hl
  have hc := log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
  unfold logRadius
  exact ⟨hn,abs_le.mpr ⟨by linarith only [hu,hc],by linarith only [hl,hc]⟩⟩

theorem initial_comparable {α ε : ℝ} (ha : α ∈ Icc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1)
    (M : ℝ) (j : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ initialWide j,
      initialKernel α ε M x ≤ exp 10 * c ∧ c ≤ exp 10 * initialKernel α ε M x := by
  let t := initialScale j
  refine ⟨exp ((2 - α) * t - ε * |t - M|),exp_pos _,?_⟩
  intro x hx
  obtain ⟨hn,hd⟩ := initial_wide_log hx
  let s := logRadius x
  have h₁ : |(2 - α) * (s - t)| ≤ 6 := by
    rw [abs_mul,abs_of_nonneg (by linarith only [ha.2] : 0 ≤ 2 - α)]
    nlinarith only [ha.1, ha.2, hd, abs_nonneg (s - t)]
  have h₂ : |t - M| ≤ √(1 + (s - M) ^ 2) + 3 := by
    have hu := abs_le_sqrt (le_add_of_nonneg_left zero_le_one : (s-M)^2 ≤ 1 + (s-M)^2)
    have h := abs_sub_le t s M
    rw [abs_sub_comm t s] at h
    linarith only [h,hd,hu]
  have h₃ : √(1 + (s - M) ^ 2) ≤ |t - M| + 4 := by
    have h : √(1 + (s - M) ^ 2) ≤ 1 + |s - M| := by
      apply (sqrt_le_left (by positivity)).mpr
      nlinarith only [sq_abs (s - M),abs_nonneg (s - M)]
    linarith only [h,abs_sub_le s t M,hd]
  rw [initialKernel,initialProfile,rpow_def_of_pos hn,← exp_add,← exp_add,← exp_add,
    exp_le_exp,exp_le_exp,show log ‖x‖ = -s by simp [s,logRadius]]
  constructor
  · linarith only [(abs_le.mp h₁).2,mul_le_mul_of_nonneg_left h₂ he.1,he.2]
  · linarith only [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_left h₃ he.1,he.2]

end RemovableSingularityLean.Weights
