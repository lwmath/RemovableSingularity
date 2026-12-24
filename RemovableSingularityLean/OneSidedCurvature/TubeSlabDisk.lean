/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith

/-!
# An interior disk near a point of the overlap

§4. First find a point with clearance half the smaller radius
from both boundaries. Moving a short way toward it from the prescribed
point gives clearance at the requested scale.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric AffineMap

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem tube_slab_clearance {z q p : Plane} {b R m : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hz : dist z p ≤ R) (hq : dist q p ≤ R - m / 2) :
    dist (lineMap z q b) p ≤ R - b * m / 2 := by
  refine (dist_triangle _ (lineMap z p b) _).trans ?_
  rw [dist_lineMap_right, ← homothety_eq_lineMap, ← homothety_eq_lineMap, dist_homothety,
    Real.norm_of_nonneg hb, Real.norm_of_nonneg (sub_nonneg.mpr hb₁)]
  linarith only [mul_le_mul_of_nonneg_left hq hb,
    mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hb₁)]

theorem tube_slab_disk {p x z : Plane} {R r t : ℝ} (ht : 0 < t) (hR : t ≤ R) (hr : t ≤ r)
    (hx : x ∈ ball p R) (hz : z ∈ ball p R ∩ ball x r) :
    ∃ w : Plane, ball w (t / 32) ⊆ (ball p R ∩ ball x r) ∩ ball z t := by
  let m := min R r
  have hm : t ≤ m := le_min hR hr
  have hm₀ := ht.trans_le hm
  have hmR : m ≤ R := min_le_left _ _
  have hmr : m ≤ r := min_le_right _ _
  let a := (m / 2) / R
  let q := lineMap x p a
  have hR₀ := ht.trans_le hR
  have ha : 0 ≤ a := div_nonneg (half_pos hm₀).le hR₀.le
  have ha₁ : a ≤ 1 := (div_le_one hR₀).mpr ((half_le_self hm₀.le).trans hmR)
  have haR : a * R = m / 2 := div_mul_cancel₀ _ hR₀.ne'
  have hxp := (mem_ball.mp hx).le
  have hqp : dist q p ≤ R - m / 2 := by
    rw [show q = lineMap x p a from rfl, dist_lineMap_right,
      Real.norm_of_nonneg (sub_nonneg.mpr ha₁)]
    linarith only [haR, mul_le_mul_of_nonneg_left hxp (sub_nonneg.mpr ha₁)]
  have hqx : dist q x ≤ r - m / 2 := by
    rw [show q = lineMap x p a from rfl, dist_lineMap_left, Real.norm_of_nonneg ha]
    linarith only [haR, hmr, mul_le_mul_of_nonneg_left hxp ha]
  have hzp := (mem_ball.mp hz.1).le
  have hzx := (mem_ball.mp hz.2).le
  have hzq : dist z q ≤ 2 * m := by
    rw [show m = min R r from rfl, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    apply le_min
    · linarith only [hm₀, hzp, hqp, dist_triangle_right z q p]
    · linarith only [hm₀, hzx, hqx, dist_triangle_right z q x]
  let b := (t / 8) / m
  have hb : 0 ≤ b := div_nonneg (by linarith) hm₀.le
  have hb₁ : b ≤ 1 := (div_le_one hm₀).mpr (by linarith)
  have hbm : b * m = t / 8 := div_mul_cancel₀ _ hm₀.ne'
  let w := lineMap z q b
  have hwp : dist w p ≤ R - b * m / 2 := tube_slab_clearance hb hb₁ hzp hqp
  have hwx : dist w x ≤ r - b * m / 2 := tube_slab_clearance hb hb₁ hzx hqx
  have hwz : dist w z ≤ t / 4 := by
    rw [show w = lineMap z q b from rfl, dist_lineMap_left, Real.norm_of_nonneg hb]
    linarith only [hbm, mul_le_mul_of_nonneg_left hzq hb]
  refine ⟨w, fun y hy => ?_⟩
  have hyw := mem_ball.mp hy
  exact ⟨⟨mem_ball.mpr (by linarith only [ht, hbm, hyw, hwp, dist_triangle y w p]),
    mem_ball.mpr (by linarith only [ht, hbm, hyw, hwx, dist_triangle y w x])⟩,
    mem_ball.mpr (by linarith only [ht, hyw, hwz, dist_triangle y w z])⟩

end RemovableSingularityLean.OneSidedCurvature
