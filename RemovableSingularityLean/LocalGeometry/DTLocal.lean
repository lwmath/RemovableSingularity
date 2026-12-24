/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTAnnulus
import RemovableSingularityLean.LocalGeometry.DTSpread
import RemovableSingularityLean.LocalGeometry.DTPeak
import RemovableSingularityLean.LocalGeometry.DTFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Harnack comparison for the gap equation

§2. Use the same power for the distance weight and the radial
profile. The unknown radius of the selected disk cancels out.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff


local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem dt_local {ν K R : ℝ} (hν : 0 < ν) (hK : 0 < K) (hR : 0 < R) (hR' : 4*R ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A : E → Mat} {v : E → ℝ} {U : Set E} {x y : E},
      dtPositive ν K A v U → closedBall x (5*R) ⊆ U → dist y x ≤ R → v x ≤ C * v y := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*K/ν)
  have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    rintro rfl
    simp only [Nat.cast_zero] at hm
    exact (not_lt_of_ge (by positivity)) hm)
  have hex : 2*K < (m+1 : ℝ)*ν := by linarith [(div_lt_iff₀ hν).mp hm]
  let n := 2*m
  obtain ⟨η,hη,hη',hlevel⟩ := dt_near_level hν hK (show (0 : ℝ) < 2^n by positivity)
  let a := (R * (η/2))^n
  have ha : 0 < a := by unfold a; positivity
  refine ⟨max 1 (2/a),le_max_left ..,?_⟩
  intro A v U x y h hu hy
  have hx : closedBall x R ⊆ U := (closedBall_subset_closedBall (by linarith : R ≤ 5*R)).trans hu
  obtain ⟨p,hp,d,hd,hd',hb,hpeak,hs⟩ := dt_peak h hR hx (by unfold n; omega : 0 < n)
  have hh := hlevel h (half_pos hd) (by linarith) hb hs
  have hp' := mem_closedBall.mp hp
  have hr : η * (d/2) ≤ 1 := by nlinarith
  have hsub : closedBall p (4*R) ⊆ U := fun z hz => hu
    (mem_closedBall.mpr (by linarith only [dist_triangle z p x, mem_closedBall.mp hz, hp']))
  have hym : dist y p ≤ 4*R/2 := by linarith [dist_triangle y x p, dist_comm x p]
  have hl := dt_spread hν hK hm' hex (by positivity) hr hR' (half_pos (h.1 p (hx hp)))
    h hsub hh y hym
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 (2/a)) (h.1 y (hx hy)).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  calc
    v x * a = v x * R^n * (η/2)^n := by rw [show a = _ from mul_pow R (η/2) n, mul_assoc]
    _ ≤ v p * d^n * (η/2)^n := mul_le_mul_of_nonneg_right hpeak (by positivity)
    _ = 2 * (v p/2 * (η * (d/2))^(2*m)) := by
      rw [mul_assoc, ← mul_pow, show d * (η/2) = η * (d/2) by ring]
      unfold n
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by norm_num)

end RemovableSingularityLean.LocalGeometry
