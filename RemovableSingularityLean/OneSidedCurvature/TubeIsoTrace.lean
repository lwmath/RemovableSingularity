/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIsoPerturb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace errors in the logarithmic tilt estimate

§4. Bound the principal trace, its contraction with the
tilt, and the term containing the stationary trace defect.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set
open InnerProductSpace
open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Op" => E3 →L[ℝ] E3

variable {R A L T : Op} {K d a b : ℝ}

theorem tube_iso_trace_bounds (hR : ‖R‖ ≤ K) (hT : ‖T‖ ≤ d) (v : E3) :
    |∑ i, ⟪R (T (R (b₃ i))),T (b₃ i)⟫| ≤ 3 * K ^ 2 * d ^ 2 ∧
      |⟪R v,T (R v)⟫| ≤ K ^ 2 * d * ‖v‖ ^ 2 := by
  have hK := (norm_nonneg _).trans hR
  have hd := (norm_nonneg _).trans hT
  have h (x : E3) := (T.le_of_opNorm_le hT _).trans
    (mul_le_mul_of_nonneg_left (R.le_of_opNorm_le hR x) hd)
  constructor
  · have hi (i : Fin 3) : |⟪R (T (R (b₃ i))),T (b₃ i)⟫| ≤ K ^ 2 * d ^ 2 := by
      have hb := (R.le_of_opNorm_le hR _).trans (mul_le_mul_of_nonneg_left (h (b₃ i)) hK)
      refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul hb (T.le_of_opNorm_le hT _)
        (norm_nonneg _) (by positivity)).trans_eq ?_)
      rw [(b₃).orthonormal.1]
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (R.le_of_opNorm_le hR _) (h v)
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

theorem tube_iso_trace_error {Z t X u : ℝ} {v : E3}
    (hR : ‖R‖ ≤ K) (hT : ‖T‖ ≤ d) (ha : ‖A - R‖ ≤ K * u)
    (hu : 0 ≤ u) (ht : |t| ≤ K * u)
    (hZ : Z = ∑ i, ⟪R (T (R (b₃ i))),T (b₃ i)⟫)
    (he : 2 * X - Z * ⟪R v,v⟫ = t * (2 * ⟪R v,T (R v)⟫ - t * ⟪R v,v⟫))
    (hpos : 0 ≤ ⟪R v,v⟫) :
    2 * X ≤ Z * ⟪A v,v⟫ + 3 * K ^ 3 * u * (1 + d) * d * ‖v‖ ^ 2 := by
  have hK := (norm_nonneg _).trans hR
  have hd := (norm_nonneg _).trans hT
  obtain ⟨hz,hv⟩ := tube_iso_trace_bounds hR hT v
  rw [← hZ] at hz
  have h₁ := (le_abs_self _).trans (show |t * ⟪R v,T (R v)⟫| ≤
      K * u * (K ^ 2 * d * ‖v‖ ^ 2) by
    rw [abs_mul]
    exact mul_le_mul ht hv (abs_nonneg _) (by positivity))
  have h₂ : |⟪R v,v⟫ - ⟪A v,v⟫| ≤ K * u * ‖v‖ * ‖v‖ := by
    rw [abs_sub_comm,← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((A - R).le_of_opNorm_le ha _) (norm_nonneg _))
  have h₃ := (le_abs_self (Z * (⟪R v,v⟫ - ⟪A v,v⟫))).trans
    ((abs_mul _ _).trans_le (mul_le_mul hz h₂ (abs_nonneg _) (by positivity)))
  linarith only [he,h₁,h₃,mul_nonneg (sq_nonneg t) hpos,
    show 0 ≤ K ^ 3 * u * d * ‖v‖ ^ 2 by positivity]

end RemovableSingularityLean.OneSidedCurvature
