/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteEquation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Position and normal of White's rescaled graph

§2 and §3. The slope and Hessian bounds on the fixed disk
control the two arguments of the integrand in the graph equation.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Metric InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The position and unnormalized normal stay in a fixed region away from
the zero section and together obey a uniform Lipschitz bound. -/
theorem white_graph_jet {s t : ℝ} {q m : E3} {j : Plane →ₗᵢ[ℝ] E3} {v : Plane → ℝ}
    (hq : ‖q‖ < 1 / 4) (ht : 0 < t) (ht' : t < 1 / 4) (hm : ‖m‖ = 1)
    (hj : ∀ w, ⟪m, w⟫ = 0 ↔ ∃ z, j z = w)
    (hg : ∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧
      ‖j y + v y • m‖ ≤ 1 ∧ ∀ b c : Plane, ‖b‖ = 1 → ‖c‖ = 1 →
        |fderiv ℝ (fderiv ℝ v) y b c| ≤ 54) :
    let Z := fun y => (q + t • (j y + v y • m), m - j (gradient v y))
    (∀ y ∈ ball 0 s, ‖(Z y).1‖ ≤ 1 / 2 ∧ 1 ≤ ‖(Z y).2‖ ∧ ‖(Z y).2‖ ≤ 3 ∧
      ⟪m, (Z y).2⟫ = 1 ∧ |v y| ≤ 1) ∧
    ∀ y ∈ ball 0 s, ∀ z ∈ ball 0 s, dist (Z y) (Z z) ≤ 54 * dist y z := by
  have hperp (x : Plane) : ⟪m, j x⟫ = 0 := (hj _).2 ⟨x, rfl⟩
  dsimp only
  constructor
  · intro y hy
    obtain ⟨_, hd, hpos, _⟩ := hg y hy
    have hn : ⟪m, m - j (gradient v y)⟫ = 1 := by
      rw [inner_sub_right, hperp, real_inner_self_eq_norm_sq, hm, one_pow, sub_zero]
    refine ⟨(norm_add_le _ _).trans ?_, ?_, (norm_sub_le _ _).trans ?_, hn, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ht.le]
      linarith only [hq, ht', mul_le_of_le_one_right ht.le hpos]
    · simpa only [hn, hm, one_mul] using real_inner_le_norm m (m - j (gradient v y))
    · rw [hm, j.norm_map, ← (toDual ℝ Plane).norm_map (gradient v y), toDual_gradient]
      linarith only [hd]
    · have h := abs_real_inner_le_norm m (j y + v y • m)
      rw [inner_add_right, hperp, zero_add, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hm, one_pow, mul_one, one_mul] at h
      exact h.trans hpos
  · intro y hy z hz
    have hc := convex_ball (0 : Plane) s
    rw [Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    constructor
    · have hv := hc.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => (hg x hx).1.differentiableAt (by norm_num))
        (fun x hx => (hg x hx).2.1) hz hy
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le,
        add_sub_add_comm]
      refine (mul_le_of_le_one_left (norm_nonneg _) (ht'.le.trans (by norm_num))).trans
        ((norm_add_le _ _).trans ?_)
      rw [← map_sub, j.norm_map, ← sub_smul, norm_smul, hm, mul_one]
      linarith only [hv, norm_nonneg (y - z)]
    · have hH (x : Plane) (hx : x ∈ ball 0 s) : ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ 54 := by
        refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun b hb => ?_
        refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun c hc => ?_
        rw [Real.norm_eq_abs]
        exact (hg x hx).2.2.2 b c hb hc
      rw [sub_sub_sub_cancel_left, ← map_sub, j.norm_map, norm_sub_rev,
        ← (toDual ℝ Plane).norm_map (gradient v y - gradient v z), map_sub,
        toDual_gradient, toDual_gradient]
      exact hc.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => ((hg x hx).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero) hH hz hy

end RemovableSingularityLean.RemovalCriteria
