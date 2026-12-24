/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCritical
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating the squared speed

§7. Work with h = ⟨x,n⟩/r and differentiate
r²(1−h²) = r²−⟨x,n⟩². This avoids dividing by the speed.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "D" => fderiv ℝ

/-- An ambient representative of γ² for the local unit normal n. -/
@[expose] noncomputable def radialSpeedSq (n : E3 → E3) (y : E3) : ℝ :=
  1 - (⟪y,n y⟫ / ‖y‖)^2

theorem radial_speed_derivative {n : E3 → E3} {x w : E3}
    (hx : x ≠ 0) (hd : DifferentiableAt ℝ n x) (ht : ⟪n x,w⟫ = 0) :
    let h := ⟪x,n x⟫/‖x‖
    DifferentiableAt ℝ (radialSpeedSq n) x ∧
    ‖x‖ * D (radialSpeedSq n) x w = 2 * (h^2 * (⟪x,w⟫/‖x‖) - h * ⟪x,D n x w⟫) := by
  intro h
  let r := fun y : E3 => ⟪y,y⟫
  let j := fun y : E3 => ⟪y,n y⟫
  have hi : DifferentiableAt ℝ (fun y : E3 => y) x := differentiableAt_id
  have hr : DifferentiableAt ℝ r x := hi.inner ℝ hi
  have hj : DifferentiableAt ℝ j x := hi.inner ℝ hd
  have hb : DifferentiableAt ℝ (radialSpeedSq n) x := by
    change DifferentiableAt ℝ (fun y => 1 - (j y/‖y‖)^2) x
    simp only [div_eq_mul_inv]
    exact (differentiableAt_const (1:ℝ)).sub
      ((hj.mul ((hi.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx))).pow 2)
  have he : (fun y => r y * radialSpeedSq n y) =ᶠ[𝓝 x] fun y => r y - j y * j y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    have hu := norm_ne_zero_iff.mpr hy
    unfold r radialSpeedSq j
    rw [real_inner_self_eq_norm_sq]
    field_simp
  have hr' : D r x w = 2 * ⟪x,w⟫ := by
    unfold r
    rw [fderiv_inner_apply ℝ hi hi,fderiv_fun_id]
    change ⟪x,w⟫ + ⟪w,x⟫ = _
    rw [real_inner_comm x w,two_mul]
  have hj' : D j x w = ⟪x,D n x w⟫ := by
    unfold j
    rw [fderiv_inner_apply ℝ hi hd,fderiv_fun_id]
    change ⟪x,D n x w⟫ + ⟪w,n x⟫ = _
    rw [real_inner_comm (n x) w,ht,add_zero]
  have ha := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) w
  have hj₂ : DifferentiableAt ℝ (fun y => j y * j y) x := hj.mul hj
  rw [fderiv_fun_mul hr hb,fderiv_fun_sub hr hj₂,fderiv_fun_mul hj hj] at ha
  simp only [add_apply,smul_apply,sub_apply,smul_eq_mul,hr',hj'] at ha
  rw [show r x = ‖x‖^2 from real_inner_self_eq_norm_sq _, show radialSpeedSq n x = 1-h^2 from rfl,
    show j x = h*‖x‖ from (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)).symm] at ha
  refine ⟨hb,?_⟩
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hx)
  rw [mul_left_comm ‖x‖ (2:ℝ),mul_sub,mul_left_comm ‖x‖ (h^2),mul_div_cancel₀ _
    (norm_ne_zero_iff.mpr hx)]
  linarith only [ha]

theorem radial_speed_bound {n : E3 → E3} {x w : E3}
    (hx : x ≠ 0) (hn : ‖n x‖ = 1) (hd : DifferentiableAt ℝ n x)
    (ht : ⟪n x,w⟫ = 0) (hw : ‖w‖ = 1) :
    |‖x‖ * D (radialSpeedSq n) x w| ≤
      2 * ((⟪x,n x⟫/‖x‖)^2 + ‖x‖*‖D n x w‖) := by
  have ha := (radial_speed_sq (n := n) hx hn).1
  have hu : |⟪x,w⟫/‖x‖| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (norm_nonneg _),div_le_iff₀ (norm_pos_iff.mpr hx),one_mul]
    simpa only [hw,mul_one] using abs_real_inner_le_norm x w
  rw [(radial_speed_derivative hx hd ht).2,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) hu
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (abs_real_inner_le_norm _ _)

end RemovableSingularityLean.StableRemoval
