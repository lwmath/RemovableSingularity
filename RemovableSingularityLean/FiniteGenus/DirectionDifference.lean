/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonOperator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the coefficients of two stationary disks at contact

§3. The two graph jets are evaluated at a common planar point.
Track the small factor on the mixed trace separately from the principal
coefficients. The integrand is only required to be C³ off the zero section.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric Set InnerProductSpace LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : E3) 1

theorem direction_difference {F : E3 → E3 → ℝ}
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : E3) (i : Plane →ₗᵢ[ℝ] E3) (h : ℝ),
      ‖n‖ = 1 → (∀ y, ⟪n, i y⟫ = 0) → |h| ≤ 1 / 8 →
      ∀ (y : Plane) (u v : ℝ) (p q : Plane) (m : ℝ),
        ‖y‖ ≤ 1 → |u| ≤ 2 → |v| ≤ 2 → ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
        |u - v| ≤ 2 * m → ‖p - q‖ ≤ 2 * m →
        let L := i.toContinuousLinearMap
        (∀ j k, |comparisonA F h n L y u p j k - comparisonA F h n L y v q j k| ≤ C * m) ∧
        |comparisonB F h n L y u p - comparisonB F h n L y v q| ≤ |h| * (C * m) := by
  obtain ⟨K, hK, _, hlip⟩ := white_coefficient_bounds hF
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K * 2, by positivity, ?_⟩
  intro n i h hn ho hs y u v p q m hy hu hv hp hq huv hpq L
  let Z := fun (t : ℝ) (a : Plane) => (h • (i y + t • n), n - i a)
  have hm (t : ℝ) (a : Plane) (ht : |t| ≤ 2) (ha : ‖a‖ ≤ 1) :
      Z t a ∈ Set.prod (closedBall (0 : E3) (1 / 2))
        (closedBall (0 : E3) 3 ∩ {z | 1 ≤ ‖z‖}) := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · change ‖h • (i y + t • n)‖ ≤ 1 / 2
      rw [norm_smul, Real.norm_eq_abs]
      have ht' := norm_add_le (i y) (t • n)
      rw [i.norm_map, norm_smul, hn, Real.norm_eq_abs] at ht'
      exact (mul_le_mul hs (show ‖i y + t • n‖ ≤ 3 by linarith)
        (norm_nonneg _) (by norm_num)).trans (by norm_num)
    · apply (norm_sub_le n (i a)).trans
      rw [i.norm_map, hn]
      linarith
    · have hinner := real_inner_le_norm n (n - i a)
      rw [inner_sub_right, ho, real_inner_self_eq_norm_sq, hn] at hinner
      change 1 ≤ ‖n - i a‖
      linarith
  have hd : dist (Z u p) (Z v q) ≤ 2 * m := by
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · change dist (h • (i y + u • n)) (h • (i y + v • n)) ≤ _
      rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, ← sub_smul,
        norm_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hs.trans (by norm_num))).trans huv
    · change dist (n - i p) (n - i q) ≤ _
      rwa [dist_eq_norm, sub_sub_sub_cancel_left, ← map_sub, i.norm_map, norm_sub_rev]
  have hle : K * dist (Z u p) (Z v q) ≤ K * 2 * m := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hd hk.le
  obtain ⟨ha, hb⟩ := hlip _ (hm u p hu hp) _ (hm v q hv hq)
  constructor
  · intro j k
    let P := fun (x : E3 × E3) => fderiv ℝ (fderiv ℝ (F x.1)) x.2
    let T := P (Z u p) - P (Z v q)
    have hT : ‖T‖ ≤ K * 2 * m := ha.trans hle
    change |T (i (e j)) (i (e k))| ≤ _
    rw [← Real.norm_eq_abs]
    simpa using (T (i (e j))).le_of_opNorm_le (T.le_of_opNorm_le hT (i (e j))) (i (e k))
  · unfold comparisonB
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb.trans hle) (abs_nonneg _)

end RemovableSingularityLean.FiniteGenus
