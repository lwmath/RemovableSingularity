/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeakGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Picking the scale of a large Hessian

For the interior estimate of §2, maximize the product of
the Hessian norm with distance to the boundary of an intermediate
disk. In units of the reciprocal of the selected norm we have room
for any fixed disk, and the rescaled norm stays bounded by two.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ


/-- A point and scale for a nonnegative function violating a uniform bound. -/
theorem slope_pick {r R d : ℝ} (hr' : r < 1) (hR : 0 < R) (hd : 0 < d) :
    ∃ B : ℝ, 0 < B ∧ ∀ F : Plane → ℝ, ContinuousOn F (ball (0 : Plane) 1) →
      (∀ y ∈ ball (0 : Plane) 1, 0 ≤ F y) →
      (∃ x ∈ ball (0 : Plane) r, B < F x) →
      ∃ (a : Plane) (t : ℝ), 0 < t ∧ t ≤ d ∧ t * F a = 1 ∧
        ∀ z ∈ ball (0 : Plane) R, a + t • z ∈ ball (0 : Plane) 1 ∧
          t * F (a + t • z) ≤ 2 := by
  obtain ⟨s, hrs, hs⟩ := exists_between hr'
  have hsr := sub_pos.mpr hrs
  refine ⟨(2 * R + d⁻¹) / (s - r), by positivity, ?_⟩
  rintro F hc hn ⟨x, hx, hxF⟩
  have sub := closedBall_subset_ball hs (x := (0 : Plane))
  have hxs : x ∈ closedBall (0 : Plane) s :=
    ball_subset_closedBall (ball_subset_ball hrs.le hx)
  obtain ⟨a, ha, ham⟩ := (isCompact_closedBall (0 : Plane) s).exists_isMaxOn
    ⟨x, hxs⟩ ((continuousOn_const.sub continuous_norm.continuousOn).mul (hc.mono sub)
      : ContinuousOn (fun y => (s - ‖y‖) * F y) (closedBall (0 : Plane) s))
  have hA : 2 * R + d⁻¹ < (s - ‖a‖) * F a := by
    refine ((div_lt_iff₀ hsr).mp hxF).trans_le (le_trans ?_ (ham hxs))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mem_ball_zero_iff.mp hx).le _) (hn x (sub hxs))
  have hFa : d⁻¹ < F a :=
    (show d⁻¹ < 2 * R + d⁻¹ by linarith).trans (hA.trans_le
      (mul_le_of_le_one_left (hn a (sub ha)) (by linarith [norm_nonneg a])))
  have haf := lt_trans (inv_pos.mpr hd) hFa
  refine ⟨a, (F a)⁻¹, inv_pos.mpr haf, (inv_le_comm₀ haf hd).mpr hFa.le,
    inv_mul_cancel₀ haf.ne', ?_⟩
  intro z hz
  let y := a + (F a)⁻¹ • z
  have hsmall : 2 * ‖(F a)⁻¹ • z‖ < s - ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr haf).le, inv_mul_eq_div,
      ← mul_div_assoc, div_lt_iff₀ haf]
    linarith only [hA, mem_ball_zero_iff.mp hz, inv_pos.mpr hd]
  have hdist : s - ‖a‖ ≤ 2 * (s - ‖y‖) := by
    dsimp only [y]
    linarith only [hsmall, norm_add_le a ((F a)⁻¹ • z)]
  have ha' : 0 < s - ‖a‖ := by linarith [norm_nonneg ((F a)⁻¹ • z)]
  have hy : y ∈ closedBall (0 : Plane) s := mem_closedBall_zero_iff.mpr (by linarith)
  refine ⟨sub hy, ?_⟩
  change (F a)⁻¹ * F y ≤ 2
  rw [inv_mul_le_iff₀ haf]
  apply le_of_mul_le_mul_left _ ha'
  calc
    _ ≤ 2 * (s - ‖y‖) * F y := mul_le_mul_of_nonneg_right hdist (hn y (sub hy))
    _ = 2 * ((s - ‖y‖) * F y) := mul_assoc _ _ _
    _ ≤ 2 * ((s - ‖a‖) * F a) := mul_le_mul_of_nonneg_left (ham hy) (by norm_num)
    _ = _ := by ring

end RemovableSingularityLean.LocalGeometry
