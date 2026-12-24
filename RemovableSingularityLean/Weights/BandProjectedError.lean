/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRaise
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error in raising a projected covector at a nearby point

§6. The change in the radial normalization and the error
in the projected differential each cost at most twice the relative
tolerance times the norm of the field.
-/

public section

namespace RemovableSingularityLean.Weights

open LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

theorem band_projected_error {n x y Z : E3} {Q : E3 →L[ℝ] E3} {ε : ℝ}
    (hn : ‖n‖ = 1) (hr : 0 < ‖x‖) (hy : 0 < ‖y‖) (hε : 0 < ε) (he : ε ≤ 1 / 2)
    (hd : ‖y - x‖ ≤ ε * ‖x‖) (hQ : ‖Q - svProj n‖ ≤ ε) :
    ‖bandRaise x ((innerSL ℝ (‖y‖⁻¹ • Z)).comp Q) - svProj n Z‖ ≤ 4 * ε * ‖Z‖ := by
  have hxy : |‖x‖ - ‖y‖| ≤ ε * ‖x‖ := by
    rw [abs_sub_comm]
    exact (abs_norm_sub_norm_le y x).trans hd
  have hratio : ‖x‖ / ‖y‖ ≤ 2 := by
    rw [div_le_iff₀ hy]
    linarith only [(abs_le.mp hxy).2,mul_le_mul_of_nonneg_right he hr.le]
  have hdiff : |‖x‖ / ‖y‖ - 1| ≤ 2 * ε := by
    rw [div_sub_one hy.ne',abs_div,abs_norm]
    exact (div_le_div_of_nonneg_right hxy hy.le).trans (by
      rw [mul_div_assoc,mul_comm 2]
      exact mul_le_mul_of_nonneg_left hratio hε.le)
  have heq : (innerSL ℝ (‖y‖⁻¹ • Z)).comp Q = innerSL ℝ (Q.adjoint (‖y‖⁻¹ • Z)) := by
    ext v
    exact (ContinuousLinearMap.adjoint_inner_left Q v _).symm
  have hproj : Q.adjoint Z - svProj n Z = (Q - svProj n).adjoint Z := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_sub_left,ContinuousLinearMap.adjoint_inner_left,tube_proj_inner,
      ContinuousLinearMap.adjoint_inner_left,sub_apply,inner_sub_right]
  have herr : ‖Q.adjoint Z - svProj n Z‖ ≤ ε * ‖Z‖ := by
    rw [hproj]
    exact ((Q - svProj n).adjoint.le_opNorm Z).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint.norm_map _).le.trans hQ)
        (norm_nonneg _))
  rw [heq,band_raise_inner,map_smul,smul_smul,← div_eq_mul_inv]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((‖x‖ / ‖y‖) • svProj n Z) _).trans ?_
  rw [← smul_sub,
    show (‖x‖ / ‖y‖) • svProj n Z - svProj n Z = (‖x‖ / ‖y‖ - 1) • svProj n Z by
      rw [sub_smul,one_smul],
    norm_smul,norm_smul,
    Real.norm_of_nonneg (div_nonneg hr.le hy.le),Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul hratio herr (norm_nonneg _) zero_le_two)
    (mul_le_mul hdiff (tube_proj_le hn Z) (norm_nonneg _) (mul_nonneg zero_le_two hε.le))).trans_eq
      (by ring)

end RemovableSingularityLean.Weights
