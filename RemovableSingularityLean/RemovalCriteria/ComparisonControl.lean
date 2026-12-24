/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonOperator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Hölder control for the linear equation along a comparison graph

§3. The displacement varies at most linearly, and the normal at most
with the square root of the distance. Keep the small factor |h| on the
entire Hölder norm of the mixed trace.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "K" => closedBall (0 : Plane) 1
local notation "B" => ball (0 : E3) 1
local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ

private theorem entry_bound {P : Bilin} {M : ℝ} (h : ‖P‖ ≤ M)
    (i : Plane →ₗᵢ[ℝ] E3) (j k : Fin 2) : |P (i (e j)) (i (e k))| ≤ M := by
  rw [← Real.norm_eq_abs]
  simpa using (P (i (e j))).le_of_opNorm_le (P.le_of_opNorm_le h (i (e j))) (i (e k))

theorem comparison_control {F : E3 → E3 → ℝ}
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (n : E3) (i : Plane →ₗᵢ[ℝ] E3) (h : ℝ),
      ‖n‖ = 1 → (∀ y, ⟪n, i y⟫ = 0) → |h| ≤ 1 / 8 →
      ∀ (u : K → ℝ) (g : K → Plane),
        (∀ y, |u y| ≤ 2) → (∀ y, ‖g y‖ ≤ 1) →
        (∀ y z, |u y - u z| ≤ dist y z) →
        (∀ y z, ‖g y - g z‖ ≤ 2 * Real.sqrt (dist y z)) →
        let A := fun y : K => comparisonA F h n i.toContinuousLinearMap y.val (u y) (g y)
        let f := fun y : K => comparisonB F h n i.toContinuousLinearMap y.val (u y) (g y)
        (∀ y j k, |A y j k| ≤ M) ∧
        (∀ y z j k, |A y j k - A z j k| ≤ M * Real.sqrt (dist y z)) ∧
        (∀ y, |f y| ≤ |h| * M) ∧
        (∀ y z, |f y - f z| ≤ |h| * M * Real.sqrt (dist y z)) := by
  obtain ⟨C, hC, hsize, hlip⟩ := white_coefficient_bounds hF
  refine ⟨C * 2, by linarith, ?_⟩
  intro n i h hn ho hs u g hu hg hu' hg' A f
  let Z := fun y : K => (h • (i y.val + u y • n), n - i (g y))
  have hy (y : K) : ‖y.val‖ ≤ 1 := mem_closedBall_zero_iff.mp y.property
  have hm (y : K) : Z y ∈ Set.prod (closedBall (0 : E3) (1 / 2))
      (closedBall (0 : E3) 3 ∩ {z | 1 ≤ ‖z‖}) := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · change ‖h • (i y.val + u y • n)‖ ≤ 1 / 2
      rw [norm_smul, Real.norm_eq_abs]
      have ht := norm_add_le (i y.val) (u y • n)
      rw [i.norm_map, norm_smul, hn, Real.norm_eq_abs] at ht
      exact (mul_le_mul hs (show ‖i y.val + u y • n‖ ≤ 3 by linarith [hy y, hu y])
        (norm_nonneg _) (by norm_num)).trans (by norm_num)
    · apply (norm_sub_le n (i (g y))).trans
      rw [i.norm_map, hn]
      linarith [hg y]
    · have hinner := real_inner_le_norm n (n - i (g y))
      rw [inner_sub_right, ho, real_inner_self_eq_norm_sq, hn] at hinner
      change 1 ≤ ‖n - i (g y)‖
      linarith
  have hd (y z : K) : dist (Z y) (Z z) ≤ 2 * Real.sqrt (dist y z) := by
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · have hd₀ : dist y z ≤ 2 := by
        change dist y.val z.val ≤ 2
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hy y, hy z])
      have hd₁ : dist y z ≤ 2 * Real.sqrt (dist y z) := by
        nlinarith [Real.sq_sqrt (dist_nonneg (x := y) (y := z)), Real.sqrt_nonneg (dist y z),
          dist_nonneg (x := y) (y := z)]
      change dist (h • (i y.val + u y • n)) (h • (i z.val + u z • n)) ≤ _
      rw [dist_eq_norm, ← smul_sub, add_sub_add_comm, ← map_sub, ← sub_smul,
        norm_smul, Real.norm_eq_abs]
      apply le_trans _ hd₁
      have ha := norm_add_le (i (y.val - z.val)) ((u y - u z) • n)
      rw [i.norm_map, norm_smul, hn, Real.norm_eq_abs, ← dist_eq_norm] at ha
      have he : dist y.val z.val = dist y z := rfl
      rw [he] at ha
      exact (mul_le_mul hs (show ‖i (y.val - z.val) + (u y - u z) • n‖ ≤ 2 * dist y z by
        linarith [hu' y z]) (norm_nonneg _) (by norm_num)).trans (by linarith [dist_nonneg (x := y) (y := z)])
    · change dist (n - i (g y)) (n - i (g z)) ≤ _
      rw [dist_eq_norm, sub_sub_sub_cancel_left, ← map_sub, i.norm_map, norm_sub_rev]
      exact hg' y z
  have hc : 0 ≤ C := by linarith
  have he (y z : K) : C * dist (Z y) (Z z) ≤ C * 2 * Real.sqrt (dist y z) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd y z) hc
  refine ⟨fun y j k => entry_bound ((hsize (Z y) (hm y)).1.trans (by linarith)) i j k,
    fun y z j k => entry_bound (((hlip _ (hm y) _ (hm z)).1).trans (he y z)) i j k, ?_, ?_⟩
  · intro y
    unfold f comparisonB
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hsize _ (hm y)).2.trans (by linarith)) (abs_nonneg _)
  · intro y z
    unfold f comparisonB
    rw [← mul_sub, abs_mul, mul_assoc |h|]
    exact mul_le_mul_of_nonneg_left (((hlip _ (hm y) _ (hm z)).2).trans (he y z)) (abs_nonneg _)

end RemovableSingularityLean.RemovalCriteria
