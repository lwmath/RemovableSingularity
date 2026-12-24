/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbing the two contractions in the logarithmic tilt estimate

§4. Only the trace and the evaluation on the tilt
occur. Compare them before division by the regularized length.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set
open InnerProductSpace
open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Op" => E3 →L[ℝ] E3

variable {R A L T : Op} {K d a b : ℝ}

private theorem tube_iso_pair {u v w z : E3} {x y s t : ℝ}
    (hR : ‖R‖ ≤ K) (hu : ‖u - w‖ ≤ x) (hv : ‖v - z‖ ≤ y)
    (hw : ‖w‖ ≤ s) (hv' : ‖v‖ ≤ t) :
    |⟪R u,v⟫ - ⟪R w,z⟫| ≤ K * x * t + K * s * y := by
  have hK := (norm_nonneg _).trans hR
  have he : ⟪R u,v⟫ - ⟪R w,z⟫ = ⟪R (u - w),v⟫ + ⟪R w,v - z⟫ := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((R.le_of_opNorm_le hR _).trans (mul_le_mul_of_nonneg_left hu hK)) hv'
      (norm_nonneg _) (by have := (norm_nonneg _).trans hu; positivity))
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
    ((R.le_of_opNorm_le hR _).trans (mul_le_mul_of_nonneg_left hw hK)) hv
    (norm_nonneg _) (by have := (norm_nonneg _).trans hw; positivity))

theorem tube_iso_perturb (hR : ‖R‖ ≤ K) (hA : ‖A‖ ≤ K) (hT : ‖T‖ ≤ d)
    (hL : ‖L‖ ≤ d) (ha : ‖A - R‖ ≤ a) (hb : ‖L - T‖ ≤ b) (v : E3) :
    let j := b * K + d * a
    |(∑ i, ⟪R (L (A (b₃ i))),L (b₃ i)⟫) - ∑ i, ⟪R (T (R (b₃ i))),T (b₃ i)⟫| ≤
      3 * (K * j * d + K * (d * K) * b) ∧
    |⟪R (L (A v)),L (A v)⟫ - ⟪R (T (R v)),T (R v)⟫| ≤
      2 * K * j * (d * K) * ‖v‖ ^ 2 := by
  intro j
  have hK := (norm_nonneg _).trans hR
  have hd := (norm_nonneg _).trans hT
  have hbp := (norm_nonneg _).trans hb
  have hc (x : E3) : ‖L (A x) - T (R x)‖ ≤ j * ‖x‖ := by
    have he : L (A x) - T (R x) = (L - T) (A x) + T ((A - R) x) := by
      rw [sub_apply,sub_apply,map_sub,sub_add_sub_cancel]
    rw [he,show j * ‖x‖ = b * (K * ‖x‖) + d * (a * ‖x‖) by unfold j; ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((L - T).le_of_opNorm_le hb _).trans
        (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le hA x) hbp)
    exact (T.le_of_opNorm_le hT _).trans
      (mul_le_mul_of_nonneg_left ((A - R).le_of_opNorm_le ha x) hd)
  have ht (x : E3) := (T.le_of_opNorm_le hT _).trans
    (mul_le_mul_of_nonneg_left (R.le_of_opNorm_le hR x) hd)
  constructor
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (i : Fin 3) := tube_iso_pair hR (hc (b₃ i))
      (show ‖L (b₃ i) - T (b₃ i)‖ ≤ b * ‖b₃ i‖ from (L - T).le_of_opNorm_le hb _)
      (ht _) (L.le_of_opNorm_le hL _)
    simpa [(b₃).orthonormal.1, mul_add] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have hl := (L.le_of_opNorm_le hL _).trans
    (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le hA v) hd)
  refine (tube_iso_pair hR (hc v) (hc v) (ht v) hl).trans_eq ?_
  ring

end RemovableSingularityLean.OneSidedCurvature
