/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
import Mathlib.Tactic.Linarith

/-!
# Absorbing the radial trace term

§3. The square of the trace in a two-frame is bounded
by twice the sum of the squared column norms. Completing the square
then absorbs the normal component in the radial divergence.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open LocalGeometry
open scoped RealInnerProductSpace

theorem growth_radial_trace {x n : E3} {s κ : ℝ} {f : Fin 2 → E3} {A : E3 →L[ℝ] E3}
    (hx : x ≠ 0) (hs : s ≤ 1) (hf : Orthonormal ℝ f)
    (hκ : κ ^ 2 = ∑ i, ‖A (f i)‖ ^ 2) :
    s ≤ (s - 2) / ‖x‖ ^ 2 * ⟪x, svProj n x⟫ +
      (2 - (∑ i, ⟪f i, A (f i)⟫) * ⟪x, n⟫) + ‖x‖ ^ 2 * κ ^ 2 := by
  have hc (i : Fin 2) : ⟪f i, A (f i)⟫ ^ 2 ≤ ‖A (f i)‖ ^ 2 := by
    simpa only [hf.1 i, one_mul, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (f i) (A (f i))) 2
  have ht : (∑ i, ⟪f i, A (f i)⟫) ^ 2 ≤ 2 * κ ^ 2 := by
    rw [hκ, Fin.sum_univ_two, Fin.sum_univ_two]
    linarith only [hc 0, hc 1, sq_nonneg (⟪f 0, A (f 0)⟫ - ⟪f 1, A (f 1)⟫)]
  have he : ⟪x, svProj n x⟫ = ‖x‖ ^ 2 - ⟪x, n⟫ ^ 2 := by
    change ⟪x, x - ⟪n, x⟫ • n⟫ = _
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
      real_inner_comm x n, sq ⟪x, n⟫]
  rw [he, div_mul_eq_mul_div, ← sub_le_iff_le_add, ← sub_le_iff_le_add,
    le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ⟪x, n⟫),
    mul_le_mul_of_nonneg_left ht (sq_nonneg (‖x‖ ^ 2)), sq_nonneg ⟪x, n⟫,
    sq_nonneg (‖x‖ ^ 2 * (∑ i, ⟪f i, A (f i)⟫) - ⟪x, n⟫)]

end RemovableSingularityLean.RemovalCriteria
