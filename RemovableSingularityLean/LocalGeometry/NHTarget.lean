/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two Hessian differences in the normal height formula

§2. Split off the difference at the same base point and
the increment along the horizontal shift. The chain rule leaves
one further term containing the derivative of the shift.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem nh_target {u v : E → ℝ} {g : E → E} {x : E} {H δ : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hz : ContDiffAt ℝ 2 v (x + g x)) (hg : ContDiffAt ℝ 1 g x)
    (hH : ‖D (D v) (x + g x)‖ ≤ H) (hd : ‖D g x‖ ≤ δ) (hd' : δ ≤ 1) :
    let P := fun y => D v (y + g y)
    ContDiffAt ℝ 1 P x ∧ ‖D P x‖ ≤ 2*H ∧
    ∀ w z : E, ‖w‖ = 1 → ‖z‖ = 1 →
      let f := fun y => (P y - D u y) w
      ContDiffAt ℝ 1 f x ∧
      ‖D f x z‖ ≤ ‖D (D v) (x + g x) - D (D v) x‖ + |D (D (v-u)) x z w| + H*δ := by
  intro P
  have hc : ContDiffAt ℝ 1 P x := (hz.fderiv_right (m := 1) le_rfl).comp
    (f := fun y => y + g y) x (contDiffAt_id.add hg)
  have he (z) : D P x z = D (D v) (x+g x) (z + D g x z) := by
    have hh := ((hz.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp
      (f := fun y => y + g y) x ((hasFDerivAt_id x).fun_add (hg.differentiableAt one_ne_zero).hasFDerivAt)
    exact DFunLike.congr_fun hh.fderiv z
  have hp : 0 ≤ H := (norm_nonneg (D (D v) (x + g x))).trans hH
  refine ⟨hc,ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_,?_⟩
  · intro z hz'
    rw [he]
    refine ((D (D v) _).le_of_opNorm_le hH _).trans ?_
    have h := (D g x).le_of_opNorm_le (hd.trans hd') z
    rw [hz',mul_one] at h
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (by linarith)) hp
  intro w z hw hz' f
  have ha := hu.fderiv_right (m := 1) le_rfl
  refine ⟨(hc.sub ha).clm_apply contDiffAt_const,?_⟩
  have hdf := ((hc.differentiableAt one_ne_zero).hasFDerivAt.fun_sub
    (ha.differentiableAt one_ne_zero).hasFDerivAt).clm_apply (hasFDerivAt_const (𝕜 := ℝ) w x)
  have hdiff : D (v-u) =ᶠ[𝓝 x] D v - D u := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hy hy'
    exact ((hy'.differentiableAt (by decide)).hasFDerivAt.sub
      (hy.differentiableAt (by decide)).hasFDerivAt).fderiv
  have hv' := ((hv.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hid : D f x z = (D (D v) (x+g x) - D (D v) x) z w + D (D (v-u)) x z w +
      D (D v) (x+g x) (D g x z) w := by
    rw [show D f x = _ from hdf.fderiv, hdiff.fderiv_eq,
      (hv'.sub (ha.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    simp [he]
    ring
  rw [hid]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ?_ (Real.norm_eq_abs _).le)) ?_)
  · let Q := D (D v) (x+g x) - D (D v) x
    have h := (Q z).le_of_opNorm_le (Q.le_opNorm z) w
    simpa only [hw, hz', mul_one] using h
  · let Q := D (D v) (x+g x)
    have h := (Q (D g x z)).le_of_opNorm_le ((Q.le_of_opNorm_le_of_le hH
      ((D g x).le_of_opNorm_le_of_le hd hz'.le))) w
    simpa only [hw, mul_one] using h

end RemovableSingularityLean.LocalGeometry
