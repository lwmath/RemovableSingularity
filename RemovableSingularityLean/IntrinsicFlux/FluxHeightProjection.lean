/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnEnds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal projection of the two consecutive displacements

§5. Split the displacement into the turn and the
short connection in the terminal disk. The second displacement
is quadratic after projection onto the terminal normal.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_height_projection {x y n m : E3} {s t a H : ℝ} {I : ℝ≥0∞}
    (hn : ‖n‖ = 1) (hs : 0 < s) (ht : t ∈ Icc (0:ℝ) 1)
    (hfirst : E |⟪y-x,n⟫| ≤ E (2*π*s)*I) (hdiff : E ‖m-n‖ ≤ I)
    (hd : ‖x+a • n-y‖ ≤ 24*s*t)
    (hsecond : |⟪x+a • n-y,m⟫| ≤ (24*s*t)^2*H) :
    E ‖a • n‖ ≤ E (32*s)*I + E (576*s^2*t^2*H) := by
  let v := x+a • n-y
  have he : a = ⟪y-x,n⟫ + ⟪v,n-m⟫ + ⟪v,m⟫ := by
    rw [inner_sub_right,add_assoc,sub_add_cancel,← inner_add_left,
      show y-x+v = a • n by unfold v; abel,real_inner_smul_left,real_inner_self_eq_norm_sq,
      hn,one_pow,mul_one]
  have hv : |⟪v,n-m⟫| ≤ (24*s)*‖m-n‖ := by
    rw [norm_sub_rev m n]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (hd.trans (mul_le_of_le_one_right (by positivity) ht.2)) (norm_nonneg _))
  have h : ‖a • n‖ ≤ (|⟪y-x,n⟫| + 24*s*‖m-n‖) + 576*s^2*t^2*H := by
    rw [norm_smul,hn,mul_one,Real.norm_eq_abs,he]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl hv)) (hsecond.trans_eq (by ring)))
  refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_add_le.trans ?_) le_rfl))
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 24*s)]
  refine (add_le_add hfirst (mul_le_mul_right hdiff _)).trans ?_
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (by nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hs.le])) _

end RemovableSingularityLean.IntrinsicFlux
