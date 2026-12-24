/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith

/-!
# Bounds for the anisotropic position field

§3. Euler's identity gives tangency. The differential
in the position variable costs at most the lower ellipticity bound
inside the chosen radius.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped RealInnerProductSpace

theorem growth_position_bounds {F : E3 → E3 → ℝ} {x n : E3} {l L : ℝ}
    (hl : 0 < l) (hL : 0 < L) (hx : ‖x‖ ≤ l / L) (hn : ‖n‖ = 1)
    (hb : l ≤ F x n ∧ F x n ≤ L) (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hd : DifferentiableAt ℝ (F x) n) (h₁ : ‖fderiv ℝ (fun y => F y n) x‖ ≤ L)
    (h₂ : ‖fderiv ℝ (F x) n‖ ≤ L) :
    let W := F x n • x - ⟪n, x⟫ • gradient (F x) n
    ⟪n, W⟫ = 0 ∧ ‖W‖ ≤ 2 * L * ‖x‖ ∧
      l ≤ 2 * F x n + fderiv ℝ (fun y => F y n) x x := by
  have he : ⟪n, gradient (F x) n⟫ = F x n := by
    rw [real_inner_comm (gradient (F x) n) n, inner_gradient_left]
    have h := hd.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
    rw [one_smul] at h
    apply h
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [hh, abs_of_pos ht, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, he, mul_comm, sub_self]
  · have hg : ‖gradient (F x) n‖ ≤ L := ((toDual ℝ E3).symm.norm_map _).trans_le h₂
    have hi : |⟪n, x⟫| ≤ ‖x‖ := by simpa only [hn, one_mul] using abs_real_inner_le_norm n x
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hl.le.trans hb.1), Real.norm_eq_abs]
    have ha := mul_le_mul_of_nonneg_right hb.2 (norm_nonneg x)
    have hc := mul_le_mul hi hg (norm_nonneg _) (norm_nonneg _)
    linarith only [ha, hc]
  · have h := ContinuousLinearMap.le_of_opNorm_le _ h₁ x
    rw [Real.norm_eq_abs] at h
    linarith only [(abs_le.mp h).1, (le_div_iff₀ hL).mp hx, hb.1]

end RemovableSingularityLean.RemovalCriteria
