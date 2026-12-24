/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# On a graph disk of radius at most one

§2. Pass from first derivative bounds to Hölder bounds for the
height and obtain the Lipschitz bound for the horizontal displacement.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r γ L M : ℝ}

theorem nh_lip {f : E → F} (hc : ∀ x ∈ ball (0 : E) r, ContDiffAt ℝ 1 f x)
    (hd : ∀ x ∈ ball (0 : E) r, ‖D f x‖ ≤ L)
    {x y : E} (hx : x ∈ ball (0 : E) r) (hy : y ∈ ball (0 : E) r) :
    ‖f x - f y‖ ≤ L * dist x y := by
  rw [dist_eq_norm]
  exact (convex_ball (0 : E) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (hc z hz).differentiableAt one_ne_zero) hd hy hx

theorem nh_lip_bound {f : E → F} (hr : r ≤ 1) (hγ : 0 < γ) (hγ' : γ < 1)
    (hc : ∀ x ∈ ball (0 : E) r, ContDiffAt ℝ 1 f x)
    (hf : ∀ x ∈ ball (0 : E) r, ‖f x‖ ≤ L)
    (hd : ∀ x ∈ ball (0 : E) r, ‖D f x‖ ≤ M) :
    nhBound (ball 0 r) γ (L + 2*M) f := by
  constructor
  · intro x hx
    linarith only [hf x hx, (norm_nonneg _).trans (hd x hx)]
  intro x hx y hy
  have hL := (norm_nonneg _).trans (hf x hx)
  have hM := (norm_nonneg _).trans (hd x hx)
  have hxy : dist x y ≤ 2 * dist x y ^ γ := by
    rcases le_total (dist x y) 1 with h|h
    · have h₀ := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h hγ.le hγ'.le
      rw [Real.rpow_one] at h₀
      linarith [dist_nonneg (x := x) (y := y)]
    · linarith only [Real.one_le_rpow h hγ.le, hr, mem_ball.mp hx, mem_ball.mp hy,
        dist_triangle x y 0, dist_triangle x 0 y, dist_comm (0 : E) y]
  exact (nh_lip hc hd hx hy).trans ((mul_le_mul_of_nonneg_left hxy hM).trans
    (by linarith only [show 0 ≤ L * dist x y ^ γ by positivity]))

theorem nh_displacement {t : E → ℝ} {N : E → E} {H : ℝ}
    (ht : ∀ x ∈ ball (0 : E) r, ContDiffAt ℝ 1 t x ∧ ‖t x‖ ≤ L ∧ ‖D t x‖ ≤ M)
    (hN : ∀ x ∈ ball (0 : E) r, ContDiffAt ℝ 1 N x ∧ ‖N x‖ ≤ 1 ∧ ‖D N x‖ ≤ H)
    (x : E) (hx : x ∈ ball (0 : E) r) (y : E) (hy : y ∈ ball (0 : E) r) :
    ‖t x • N x - t y • N y‖ ≤ (L*H + M) * dist x y := by
  have ht' := nh_lip (fun z hz => (ht z hz).1) (fun z hz => (ht z hz).2.2) hx hy
  have hn' := nh_lip (fun z hz => (hN z hz).1) (fun z hz => (hN z hz).2.2) hx hy
  rw [show t x • N x - t y • N y = t x • (N x - N y) + (t x - t y) • N y by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul (ht x hx).2.1 hn' (norm_nonneg _)
    ((norm_nonneg _).trans (ht x hx).2.1)) ((mul_le_of_le_one_right
      (norm_nonneg _) (hN y hy).2.1).trans ht')

end RemovableSingularityLean.LocalGeometry
