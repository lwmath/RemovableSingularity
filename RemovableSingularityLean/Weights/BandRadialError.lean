/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRadialProjection
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Comparing the radial term at nearby points

§6. The inversion distance formula controls the variation of the
logarithmic radial gradient. The remaining term involves the difference
between the actual differential and the tangent projection.
-/

public section

namespace RemovableSingularityLean.Weights

open LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

theorem band_radial_error {S : Set E3} {x y : E3} {Q : E3 →L[ℝ] E3} {ε : ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hr : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hε : 0 < ε) (he : ε ≤ 1 / 2) (hd : ‖y - x‖ ≤ ε * ‖x‖)
    (hQ : ‖Q - svProj (gapBaseNormal S x x)‖ ≤ ε) :
    ‖bandRaise x ((innerSL ℝ ((‖y‖ ^ 2)⁻¹ • y)).comp Q) - bandR S x‖ ≤ 10 * ε := by
  let v := fun z : E3 => (‖z‖ ^ 2)⁻¹ • z
  let n := gapBaseNormal S x x
  let P := svProj n
  have hd' : ‖x‖ ≤ 2 * ‖y‖ := by
    linarith [mul_le_mul_of_nonneg_right he hr.le, (abs_le.mp (abs_norm_sub_norm_le y x)).1]
  have hv : ‖v y - v x‖ ≤ ε / ‖y‖ := by
    have h : ‖v y - v x‖ = 1 / (‖y‖ * ‖x‖) * ‖y - x‖ := by
      simpa only [v, one_div, inv_pow, one_pow, dist_eq_norm] using
        dist_div_norm_sq_smul (norm_pos_iff.mp hy) (norm_pos_iff.mp hr) 1
    rw [h]
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1 / (‖y‖ * ‖x‖))).trans ?_
    exact le_of_eq (by field_simp)
  have ha : ‖(Q - P).adjoint (v y)‖ ≤ ε / ‖y‖ := by
    have hy' : ‖v y‖ = ‖y‖⁻¹ := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    refine ((Q - P).adjoint.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, hy', div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hQ (by positivity)
  have hu : (innerSL ℝ (v y)).comp Q =
      innerSL ℝ ((Q - P).adjoint (v y) + P (v y)) := by
    ext w
    change ⟪v y, Q w⟫ = ⟪(Q - P).adjoint (v y) + svProj n (v y), w⟫
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, tube_proj_inner,
      sub_apply, inner_sub_right, sub_add_cancel]
  have hx' : ‖x‖ • v x = ‖x‖⁻¹ • x := by
    dsimp only [v]
    rw [smul_smul, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [hu, band_raise_inner, band_radial_projection hs hx hr, ← hx',
    map_smul P ‖x‖ (v x), ← smul_sub, add_sub_assoc, ← map_sub P, norm_smul, Real.norm_of_nonneg hr.le]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ha ((tube_proj_le (norm_gapBaseNormal hs hx) _).trans hv))) hr.le).trans ?_
  rw [← add_div, ← mul_div_assoc, div_le_iff₀ hy]
  linarith [mul_le_mul_of_nonneg_right hd' hε.le, mul_pos hε hy]

end RemovableSingularityLean.Weights
