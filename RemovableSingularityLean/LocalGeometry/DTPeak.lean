/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting a disk for the lower comparison

§2. Maximize the height times a power of the distance to the
boundary. Retaining half the distance keeps the local upper bound
uniform even if the maximizing point approaches the boundary.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff


local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem dt_peak {ν K R : ℝ} {x : E} {A : E → Mat} {v : E → ℝ} {U : Set E}
    (h : dtPositive ν K A v U) (hR : 0 < R) (hu : closedBall x R ⊆ U)
    {n : ℕ} (hn : 0 < n) :
    ∃ p ∈ closedBall x R, ∃ d : ℝ, 0 < d ∧ d ≤ R ∧ ball p (d/2) ⊆ U ∧
      v x * R^n ≤ v p * d^n ∧ (∀ y ∈ ball p (d/2), v y ≤ 2^n * v p) := by
  let f := fun y => v y * (R - dist y x)^n
  have hc : ContinuousOn f (closedBall x R) := fun y hy =>
    ((h.2.1 y (hu hy)).continuousAt.mul
      ((continuousAt_const.sub (continuousAt_id.dist continuousAt_const)).pow n)).continuousWithinAt
  have hx := mem_closedBall_self (x := x) hR.le
  obtain ⟨p,hp,hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨x,hx⟩ hc
  let d := R - dist p x
  have hpx : v x * R^n ≤ v p * d^n := by simpa only [f,dist_self,sub_zero] using (show f x ≤ f p from hmax hx)
  have hd : 0 < d := by
    refine lt_of_le_of_ne (sub_nonneg.mpr (mem_closedBall.mp hp)) fun he => ?_
    have hl := (mul_pos (h.1 x (hu hx)) (pow_pos hR n)).trans_le hpx
    rw [← he, zero_pow hn.ne', mul_zero] at hl
    exact hl.false
  have hdist (y) (hy : y ∈ ball p (d/2)) : d/2 ≤ R - dist y x := by
    have := dist_triangle y p x
    have ht := mem_ball.mp hy
    unfold d at *
    linarith
  have hy' (y) (hy : y ∈ ball p (d/2)) : y ∈ closedBall x R :=
    mem_closedBall.mpr (by linarith only [hd, hdist y hy])
  refine ⟨p,hp,d,hd,sub_le_self _ dist_nonneg,fun y hy => hu (hy' y hy),hpx,?_⟩
  intro y hy
  refine (mul_le_mul_iff_left₀ (pow_pos (half_pos hd) n)).mp ?_
  calc
    _ ≤ f y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hd).le (hdist y hy) n)
      (h.1 y (hu (hy' y hy))).le
    _ ≤ f p := hmax (hy' y hy)
    _ = _ := by
      change v p * d^n = _
      rw [mul_comm _ (v p), mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

end RemovableSingularityLean.LocalGeometry
