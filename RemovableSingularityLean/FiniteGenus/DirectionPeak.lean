/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.Compact

/-!
# A positive interior contact for two disk graphs

Divide the height difference by the positive quadratic barrier. A positive
maximum of this quotient cannot occur on the common boundary.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Metric Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1

/-- A positive height difference produces an interior contact with a scaled barrier. -/
theorem direction_peak {u v : Plane → ℝ} (hu : ContinuousOn u K) (hv : ContinuousOn v K)
    (hb : ∀ y, ‖y‖ = 1 → u y = v y) {x : Plane} (hx : ‖x‖ ≤ 1) (h : v x < u x) :
    ∃ (y : Plane) (m : ℝ), ‖y‖ < 1 ∧ 0 < m ∧ |u y - v y| ≤ 2 * m ∧
      IsLocalMax (fun z => u z - v z - m * (2 - ‖z‖ ^ 2)) y := by
  let q := fun z : Plane => (u z - v z) / (2 - ‖z‖ ^ 2)
  have hd (z : Plane) (hz : z ∈ K) : 0 < 2 - ‖z‖ ^ 2 :=
    sub_pos.mpr ((pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz)).trans_lt one_lt_two)
  have hq : ContinuousOn q K :=
    (hu.sub hv).div (continuous_const.sub (continuous_norm.pow 2)).continuousOn
      (fun z hz => (hd z hz).ne')
  have hx' : x ∈ K := mem_closedBall_zero_iff.mpr hx
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨x, hx'⟩ hq
  let m := q y
  have hm : 0 < m := (div_pos (sub_pos.mpr h) (hd x hx')).trans_le (hmax hx')
  have he : u y - v y = m * (2 - ‖y‖ ^ 2) := (div_mul_cancel₀ _ (hd y hy).ne').symm
  have hp : 0 < u y - v y := he.symm ▸ mul_pos hm (hd y hy)
  have hy' : ‖y‖ < 1 :=
    (mem_closedBall_zero_iff.mp hy).lt_of_ne fun h₁ => hp.ne' (sub_eq_zero.mpr (hb y h₁))
  refine ⟨y, m, hy', hm, ?_, ?_⟩
  · rw [abs_of_pos hp, he, mul_comm 2 m]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hm.le
  · have hyB : y ∈ ball (0 : Plane) 1 := mem_ball_zero_iff.mpr hy'
    filter_upwards [isOpen_ball.mem_nhds hyB] with z hz
    have hz' := ball_subset_closedBall hz
    rw [he, sub_self]
    exact sub_nonpos.mpr ((div_le_iff₀ (hd z hz')).mp (hmax hz'))

end RemovableSingularityLean.FiniteGenus
