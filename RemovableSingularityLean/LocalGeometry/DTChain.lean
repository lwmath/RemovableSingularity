/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harnack comparison on an interior disk

§2. Subdivide the segment to the center into a fixed number of
steps determined by the two radii. Apply the local estimate in each
direction to keep both constants independent of the solution.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff


local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem dt_chain {r d C : ℝ} (hC : 1 ≤ C) (v : E → ℝ)
    (hc : ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball 0 r, dist y x ≤ d → v x ≤ C * v y) (n : ℕ) :
    ∀ x ∈ ball (0 : E) r, ‖x‖ ≤ n*d → v x ≤ C^n * v 0 ∧ v 0 ≤ C^n * v x := by
  induction n with
  | zero =>
    intro x _ hx
    rw [Nat.cast_zero, zero_mul] at hx
    simp [norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))]
  | succ n ih =>
    intro x hx hx'
    rw [Nat.cast_succ] at hx'
    let a := (n : ℝ)/(n+1)
    have ha : 0 ≤ a := by unfold a; positivity
    have ha' : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    let y := a • x
    have hy : ‖y‖ = a * ‖x‖ := by unfold y; rw [norm_smul, Real.norm_of_nonneg ha]
    have hy' : y ∈ ball (0 : E) r := mem_ball_zero_iff.mpr (hy.trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) ha').trans_lt (mem_ball_zero_iff.mp hx)))
    have hy'' : ‖y‖ ≤ n*d := by
      rw [hy]
      exact (mul_le_mul_of_nonneg_left hx' ha).trans (le_of_eq (by unfold a; field_simp))
    have hxy : dist x y ≤ d := by
      rw [dist_eq_norm, show x - y = (1-a) • x by rw [sub_smul,one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha')]
      exact (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr ha')).trans
        (le_of_eq (by unfold a; field_simp; ring))
    obtain ⟨hl,hu⟩ := ih y hy' hy''
    have hp := zero_le_one.trans hC
    constructor
    · rw [pow_succ', mul_assoc]
      exact (hc x hx y hy' (by rwa [dist_comm])).trans (mul_le_mul_of_nonneg_left hl hp)
    · rw [pow_succ, mul_assoc]
      exact hu.trans (mul_le_mul_of_nonneg_left (hc y hy' x hx hxy) (pow_nonneg hp _))

theorem dt_harnack {ν K r R : ℝ} (hν : 0 < ν) (hK : 0 < K) (_hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A : E → Mat} {v : E → ℝ},
      dtPositive ν K A v (ball 0 R) →
      ∀ x ∈ ball (0 : E) r, v x ≤ C * v 0 ∧ v 0 ≤ C * v x := by
  let d := min ((R-r)/5) (1/4)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hd' : 4*d ≤ 1 := by linarith [show d ≤ 1/4 from min_le_right ..]
  have hrd : r + 5*d ≤ R := by linarith [show d ≤ (R-r)/5 from min_le_left ..]
  obtain ⟨C,hC,hl⟩ := dt_local hν hK hd hd'
  obtain ⟨n,hn⟩ := exists_nat_gt (r/d)
  refine ⟨C^n,one_le_pow₀ hC,?_⟩
  intro A v h x hx
  have hc (y) (hy : y ∈ ball (0 : E) r) (z) (_ : z ∈ ball (0 : E) r) (hz : dist z y ≤ d) :
      v y ≤ C * v z := by
    refine hl h (fun u hu => mem_ball.mpr ?_) hz
    linarith only [mem_closedBall.mp hu, mem_ball.mp hy, hrd, dist_triangle u y 0]
  exact dt_chain hC v hc n x hx ((mem_ball_zero_iff.mp hx).trans ((div_lt_iff₀ hd).mp hn)).le

end RemovableSingularityLean.LocalGeometry
