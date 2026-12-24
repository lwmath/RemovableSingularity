/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interior Hölder estimates by doubling

For §2, a Zygmund bound on second differences gives every
Hölder exponent below one. At each doubling the base point stays
fixed. The doubled increments need only fit inside the larger disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {γ K M C r R d q : ℝ} {F : E → ℝ} {x : E}

private theorem holder_doubling_step {u v w s : ℝ} (hM : 0 ≤ M) (hγ : γ < 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hC : M ≤ C * (2 - (2 : ℝ) ^ γ))
    (hz : |w + u - 2 * v| ≤ M * s) (h2 : |w - u| ≤ C * (2 * s) ^ γ) :
    |v - u| ≤ C * s ^ γ := by
  have hM' := (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one hs hs' hγ.le) hM).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hs γ))
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs] at h2
  have hl := abs_le.mp (hz.trans hM')
  have hr := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith

private theorem holder_doubling (hγ : 0 < γ) (hγ' : γ < 1)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hC' : M ≤ C * (2 - (2 : ℝ) ^ γ))
    (hK : 2 * K ≤ C * q ^ γ) (hq : 0 < q) (hq' : q ≤ 1) (hd : q ≤ d)
    (hr : r + 2 * q ≤ R) (hx : x ∈ ball (0 : E) r)
    (hb : ∀ z ∈ ball (0 : E) R, |F z| ≤ K)
    (hz : ∀ z ∈ ball (0 : E) R, ∀ h : E, ‖h‖ ≤ d → z + h ∈ ball 0 R →
      z - h ∈ ball 0 R → |F (z + h) + F (z - h) - 2 * F z| ≤ M * ‖h‖) :
    ∀ (n : ℕ) (h : E), x + h ∈ ball 0 R → q ≤ 2 ^ n * ‖h‖ →
      |F (x + h) - F x| ≤ C * ‖h‖ ^ γ := by
  have hx' : x ∈ ball (0 : E) R := ball_subset_ball (by linarith : r ≤ R) hx
  have large (h : E) (hh : x + h ∈ ball 0 R) (hh' : q ≤ ‖h‖) :
      |F (x + h) - F x| ≤ C * ‖h‖ ^ γ := by
    refine (abs_sub _ _).trans ((add_le_add (hb _ hh) (hb _ hx')).trans ?_)
    rw [← two_mul]
    exact hK.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.le hh' hγ.le) hC)
  intro n
  induction n with
  | zero =>
    intro h hh hh'
    exact large h hh (by simpa using hh')
  | succ n ih =>
    intro h hh hstep
    rcases le_or_gt q ‖h‖ with hl | hl
    · exact large h hh hl
    have hh₂ : x + h + h ∈ ball (0 : E) R :=
      mem_ball_zero_iff.mpr (norm_add₃_le.trans_lt
        (by linarith [mem_ball_zero_iff.mp hx]))
    have hZ := hz _ hh h (hl.le.trans hd) hh₂ (by simpa using hx')
    rw [add_sub_cancel_right] at hZ
    have hnorm : ‖h + h‖ = 2 * ‖h‖ := by
      rw [← two_smul ℝ h, norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [add_assoc] at hh₂ hZ
    have h₂ := ih (h + h) hh₂ (by rw [hnorm, ← mul_assoc, ← pow_succ]; exact hstep)
    rw [hnorm] at h₂
    exact holder_doubling_step hM hγ' (norm_nonneg h) (hl.le.trans hq') hC' hZ h₂

/-- Scalar interior Zygmund embedding. The constant depends only on
the uniform bounds, the exponent, the available steps and the margin. -/
theorem exists_holder_bound_of_zygmund (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : r < R) (hd : 0 < d) (hK : 0 ≤ K) (hM : 0 ≤ M) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : E → ℝ,
      (∀ z ∈ ball (0 : E) R, |F z| ≤ K) →
      (∀ z ∈ ball (0 : E) R, ∀ h : E, ‖h‖ ≤ d → z + h ∈ ball 0 R →
        z - h ∈ ball 0 R → |F (z + h) + F (z - h) - 2 * F z| ≤ M * ‖h‖) →
      ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r, |F x - F y| ≤ C * dist x y ^ γ := by
  let q := min (min d 1) ((R - r) / 2)
  have hq : 0 < q := lt_min (lt_min hd one_pos) (by linarith)
  have hq' := (min_le_left (min d 1) ((R - r) / 2))
  have hr' : r + 2 * q ≤ R := by
    have hh : q ≤ (R - r) / 2 := min_le_right _ _
    linarith
  have h2 : 0 < 2 - (2 : ℝ) ^ γ := sub_pos.mpr
    ((Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hγ').trans_eq
      (Real.rpow_one _))
  let C := max (2 * K / q ^ γ) (M / (2 - (2 : ℝ) ^ γ))
  have hk : 2 * K ≤ C * q ^ γ := (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
  have hm : M ≤ C * (2 - (2 : ℝ) ^ γ) := (div_le_iff₀ h2).mp (le_max_right _ _)
  have hc : 0 ≤ C := le_trans (div_nonneg hM h2.le) (le_max_right _ _)
  refine ⟨C, hc, ?_⟩
  intro F hb hz x hx y hy
  by_cases h : x = y
  · rw [h, sub_self, abs_zero]
    positivity
  have hxy : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (q / ‖x - y‖) (by norm_num : (1 : ℝ) < 2)
  have hsum : y + (x - y) = x := add_sub_cancel _ _
  have hx' : y + (x - y) ∈ ball (0 : E) R := by
    rw [hsum]
    exact ball_subset_ball hr.le hx
  have hres := holder_doubling hγ hγ' hM hc hm hk hq (hq'.trans (min_le_right _ _))
    (hq'.trans (min_le_left _ _)) hr' hy hb hz n (x - y) hx' ((div_lt_iff₀ hxy).mp hn).le
  rwa [hsum, ← dist_eq_norm] at hres

end RemovableSingularityLean.LocalGeometry
