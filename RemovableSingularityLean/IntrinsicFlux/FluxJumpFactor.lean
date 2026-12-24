/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxConormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular Jacobian on one side of a tie

§5. Both radial directions see the same
derivative along the arc. Express the second in the first polar
frame. The argument includes opposite radial directions.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

private theorem flux_jump_square {a b c g J : ℝ} (hb : b < 1)
    (hu : b^2 + c^2 * J = 1) (ht : b*a + c*g*J = a) :
    g^2 * J = (2 - 2*b) * (a^2 + g^2 * J) / 4 := by
  have he : c*g*J = (1-b)*a := by linarith only [ht]
  have hs : (1-b)^2*a^2 = (1-b^2)*g^2*J := by
    calc
      _ = ((1-b)*a)^2 := (mul_pow _ _ 2).symm
      _ = (c*g*J)^2 := by rw [he]
      _ = (c^2*J)*g^2*J := by ring
      _ = _ := by rw [show c^2*J = 1-b^2 by linarith only [hu]]
  exact mul_left_cancel₀ (sub_pos.mpr hb).ne' (by linarith only [hs])

private theorem flux_polar_inner {L : Q →L[ℝ] E3}
    (hu : ⟪L (1,0), L (1,0)⟫ = 1) (hv : ⟪L (1,0), L (0,1)⟫ = 0) (p q : Q) :
    ⟪L p, L q⟫ = p.1*q.1 + p.2*q.2*‖L (0,1)‖^2 := by
  have he (r : Q) : L r = r.1 • L (1,0) + r.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  have hv' : ⟪L (0,1), L (1,0)⟫ = 0 := (real_inner_comm _ _).trans hv
  rw [he p,he q]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hu,hv,hv',real_inner_self_eq_norm_sq]
  ring

theorem flux_jump_factor {L : Q →L[ℝ] E3} {v w : E3} {p q : Q}
    (hu : ⟪L (1,0), L (1,0)⟫ = 1) (hv : ⟪L (1,0), L (0,1)⟫ = 0)
    (hn : ‖v‖ = 1) (hne : L (1,0) ≠ v) (hp : L p = v) (hq : L q = w)
    (ht : ⟪v,w⟫ = q.1) :
    |q.2| * ‖L (0,1)‖ = ‖L (1,0) - v‖ / 2 * ‖w‖ := by
  have hi := flux_polar_inner hu hv
  have h (r : Q) : ‖L r‖^2 = r.1^2 + r.2^2*‖L (0,1)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,hi]
    ring
  have he : ⟪L (1,0),v⟫ = p.1 := by rw [← hp,hi]; simp
  have hd : ‖L (1,0) - v‖^2 = 2 - 2*p.1 := by
    rw [norm_sub_sq_real,he,hn,← real_inner_self_eq_norm_sq,hu]
    ring
  have hb : p.1 < 1 := by
    linarith only [hd,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  have hh := hi p q
  rw [hp,hq,ht] at hh
  have he' := h p
  rw [hp,hn,one_pow] at he'
  have hj := flux_jump_square hb he'.symm hh.symm
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow,sq_abs,hj,mul_pow,div_pow,hd,← hq,h q]
  ring

end RemovableSingularityLean.IntrinsicFlux
