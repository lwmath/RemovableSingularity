/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeakQuotient
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equation for the quotients

§2. On graphs with a uniform second derivative
bound, the right side for a translated difference quotient is bounded
without using a modulus of continuity of the Hessian.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

variable {u f : Plane → ℝ} {x v : Plane} {t R r K : ℝ} {A : Plane → Mat}

private theorem divided_trace_bound (hK : 0 ≤ K) (ht : 0 < t)
    (a b : Mat) (X Y : Fin 2 → Fin 2 → ℝ)
    (hA : ∀ i j, |a i j - b i j| ≤ K * t) (hY : ∀ i j, |Y i j| ≤ K)
    (he : |(∑ i, ∑ j, b i j * Y i j) - ∑ i, ∑ j, a i j * X i j| ≤ K * t) :
    |∑ i, ∑ j, a i j * ((Y i j - X i j) / t)| ≤ K + 4 * K * K := by
  have hd : |∑ i, ∑ j, (a i j - b i j) * Y i j| ≤ 4 * (K * t * K) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (i : Fin 2) : |∑ j, (a i j - b i j) * Y i j| ≤ ∑ _j : Fin 2, K * t * K := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hA i j) (hY i j) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_smul]
    linarith
  have hid : (∑ i, ∑ j, a i j * (Y i j - X i j)) =
      (∑ i, ∑ j, (a i j - b i j) * Y i j) +
      ((∑ i, ∑ j, b i j * Y i j) - ∑ i, ∑ j, a i j * X i j) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, hid]
  exact ((abs_add_le _ _).trans (add_le_add hd he)).trans_eq (by ring)

/-- Bounds for the quotient and the linear equation it solves. In
particular, its Hessian is exactly the quotient of the two Hessians. -/
theorem graph_quotient_estimates (hK : 0 ≤ K) (hv : ‖v‖ = 1) (ht : 0 < t) (hrt : r + t ≤ R)
    (hu : ∀ x ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 u x)
    (hb : ∀ x ∈ ball (0 : Plane) R, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K)
    (hA : ∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R, ∀ i j,
      |A x i j - A y i j| ≤ K * dist x y)
    (hf : ∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R, |f x - f y| ≤ K * dist x y)
    (he : ∀ x ∈ ball (0 : Plane) R,
      (∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x (e i) (e j)) = f x) :
    let w := fun x => (u (x + t • v) - u x) / t
    ∀ x ∈ ball (0 : Plane) r, ContDiffAt ℝ 2 w x ∧ ‖fderiv ℝ w x‖ ≤ K ∧
      |∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ w) x (e i) (e j)| ≤ K + 4 * K * K ∧
      ∀ a b : Plane, fderiv ℝ (fderiv ℝ w) x a b =
        (fderiv ℝ (fderiv ℝ u) (x + t • v) a b - fderiv ℝ (fderiv ℝ u) x a b) / t := by
  intro w x hx
  let y := x + t • v
  have hv' : ‖t • v‖ = t := by rw [norm_smul_of_nonneg ht.le, hv, mul_one]
  have hx' : x ∈ ball (0 : Plane) R := ball_subset_ball (by linarith : r ≤ R) hx
  have hy : y ∈ ball (0 : Plane) R := mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt
    (by rw [hv']; linarith [mem_ball_zero_iff.mp hx]))
  have hxy : dist y x = t := by rw [dist_eq_norm, show y - x = t • v from add_sub_cancel_left _ _, hv']
  have h2 := graph_quotient_hessian (hu _ hx') (hu _ hy)
  refine ⟨?_, ?_, ?_, h2⟩
  · have htr : ContDiffAt ℝ 2 (fun z => u (z + t • v)) x :=
      (hu _ hy).comp x (contDiffAt_id.add contDiffAt_const)
    exact (htr.sub (hu _ hx')).div_const _
  · have h := (convex_ball (0 : Plane) R).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := fderiv ℝ u) (fun z hz =>
        ((hu z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) hb hx' hy
    rw [← dist_eq_norm y x, hxy] at h
    unfold w
    rw [graph_quotient_fderiv (hu _ hx') (hu _ hy)]
    refine (norm_smul_of_nonneg (inv_nonneg.mpr ht.le) (fderiv ℝ u y - fderiv ℝ u x)).trans_le ?_
    exact (inv_mul_le_iff₀ ht).mpr (h.trans_eq (mul_comm _ _))
  · unfold w
    simp_rw [h2]
    refine divided_trace_bound hK ht (A x) (A y)
      (fun i j => fderiv ℝ (fderiv ℝ u) x (e i) (e j))
      (fun i j => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) ?_ ?_ ?_
    · intro i j
      simpa only [dist_comm x y, hxy] using hA x hx' y hy i j
    · intro i j
      rw [← Real.norm_eq_abs]
      have h := (fderiv ℝ (fderiv ℝ u) y (e i)).le_of_opNorm_le
        ((fderiv ℝ (fderiv ℝ u) y).le_of_opNorm_le (hb y hy) (e i)) (e j)
      rwa [(e).orthonormal.1 i, (e).orthonormal.1 j, mul_one, mul_one] at h
    · rw [he y hy, he x hx', ← hxy]
      exact hf y hy x hx'

end RemovableSingularityLean.LocalGeometry
