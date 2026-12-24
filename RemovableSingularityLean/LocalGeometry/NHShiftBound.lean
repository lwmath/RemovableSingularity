/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHShiftMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Hölder bounds along the displaced segments

§2. Along every segment of the displacement a Hölder field
remains uniformly Hölder in the base variable. A Lipschitz bound
for the displacement preserves its linear dependence on the height.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F] {g : E → E} {r R K L H γ τ : ℝ}

/-- The radius bound gives a common Hölder bound for all the graph disks. -/
theorem nh_shift_lip_bound (hr : r ≤ 1) (hγ : 0 < γ) (hγ' : γ < 1)
    {f : E → F} (h : ∀ x ∈ ball (0 : E) r, ‖f x‖ ≤ L)
    (hl : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, ‖f x - f y‖ ≤ L * dist x y) :
    nhBound (ball 0 r) γ (2 * L) f := by
  constructor
  · intro x hx
    linarith only [norm_nonneg (f x),h x hx]
  intro x hx y hy
  have hd : dist x y ≤ 2 := by
    refine (dist_triangle x 0 y).trans ?_
    rw [dist_comm (0 : E) y]
    linarith only [mem_ball.mp hx, mem_ball.mp hy, hr]
  have hle : dist x y ≤ 2 * dist x y ^ γ := by
    rcases le_total (dist x y) 1 with hxy | hxy
    · have h' := Real.self_le_rpow_of_le_one dist_nonneg hxy hγ'.le
      linarith only [h',show 0 ≤ dist x y from dist_nonneg]
    · exact hd.trans (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hxy hγ.le))
  refine (hl x hx y hy).trans ?_
  rw [mul_comm (2:ℝ) L, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle ((norm_nonneg _).trans (h x hx))

/-- Uniform estimate for pullbacks, even before the displacement is
small enough to make each shift injective. -/
theorem nh_shift_pullback (hr : r ≤ R) (hγ : 0 < γ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    {f : E → F} (hf : nhBound (ball 0 R) γ H f)
    (hi : ∀ x ∈ ball (0 : E) r, x + g x ∈ ball 0 R)
    (hl : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, ‖g x - g y‖ ≤ K * dist x y)
    (ht : τ ∈ Icc (0 : ℝ) 1) :
    nhBound (ball 0 r) γ (H * (1+K)^γ) (fun x => f (x + τ • g x)) := by
  have hm := fun {x} hx => nh_shift_mem hr hi ht (x := x) hx
  constructor
  · intro x hx
    exact (hf.1 _ (hm hx)).trans (le_mul_of_one_le_right hH
      (Real.one_le_rpow (le_add_of_nonneg_right hK) hγ.le))
  intro x hx y hy
  rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ 1 + K) dist_nonneg]
  exact (hf.2 _ (hm hx) _ (hm hy)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
      (nh_shift_dist hl ht hx hy).2 hγ.le) hH)

end RemovableSingularityLean.LocalGeometry
