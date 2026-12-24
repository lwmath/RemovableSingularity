/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLift
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chord distortion under normal correspondence

§6. Identify the displacement with a vector orthogonal
to the tangent plane of the base. Orthogonal projection bounds the
horizontal distance by the physical chord length divided by the scale.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_normal_metric {u v t : Plane → ℝ} {a ε : ℝ} {c e : E3}
    {i : Plane →ₗᵢ[ℝ] E3} (ha : 0 < a) (hε : 0 ≤ ε)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) :
    let g := fun x => c + a • (i x + u x • e)
    let w := fun x => t x • gradient u x
    let h := fun x => c + a • (i (x - w x) + v (x - w x) • e)
    (∀ x ∈ ball 0 (1 / 2), v (x - w x) = u x + t x) →
    (∀ x ∈ ball 0 (1 / 2), ∀ y ∈ ball 0 (1 / 2),
      |t x - t y| ≤ 542 * ε * ‖x - y‖ ∧ ‖w x - w y‖ ≤ 244 * ε * ‖x - y‖) →
    (∀ x ∈ ball 0 (1 / 2),
      h x = g x + (a * t x) • (e - i (gradient u x)) ∧
      ∀ p : Plane, ⟪e - i (gradient u x),i p + fderiv ℝ u x p • e⟫ = 0) ∧
    ∀ x ∈ ball 0 (1 / 2), ∀ y ∈ ball 0 (1 / 2),
      |dist (h x) (h y) - dist (g x) (g y)| ≤ 786 * ε * dist (g x) (g y) := by
  intro g w h hroot hlip
  have hoff (x) (hx : x ∈ ball (0:Plane) (1 / 2)) :
      h x - g x = a • (t x • e - i (w x)) := by
    unfold h g
    rw [add_sub_add_left_eq_sub,← smul_sub,hroot x hx,map_sub,add_smul]
    congr 1
    abel
  constructor
  · intro x hx
    refine ⟨?_,?_⟩
    · rw [add_comm (g x),← sub_eq_iff_eq_add,hoff x hx,mul_smul,smul_sub (t x)]
      unfold w
      rw [map_smul]
    · intro p
      have ho (q : Plane) := (hi _).mpr ⟨q,rfl⟩
      rw [inner_sub_left,inner_add_right,inner_add_right,ho,real_inner_smul_right,
        real_inner_self_eq_norm_sq,he,one_pow,mul_one,i.inner_map_map,
        real_inner_smul_right,real_inner_comm e,ho,inner_gradient_left]
      simp
  intro x hx y hy
  let P := i.toContinuousLinearMap.adjoint
  have hPi (z) : P (i z) = z := DFunLike.congr_fun i.adjoint_comp_self z
  have hPe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,map_zero,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self]
  have hbase : a * ‖x - y‖ ≤ dist (g x) (g y) := by
    have H : dist (P (g x)) (P (g y)) ≤ dist (g x) (g y) := by
      simpa [P] using (white_projection_lipschitz i).dist_le_mul (g x) (g y)
    have hG (z) : P (g z) = P c + a • z := by
      simp only [g,map_add,map_smul,hPe,hPi,smul_zero,add_zero]
    rw [hG,hG,dist_add_left,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg ha.le] at H
    exact H
  rw [dist_eq_norm,dist_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_comm,hoff x hx,hoff y hy,← smul_sub,sub_sub_sub_comm,
    ← sub_smul,← map_sub,norm_smul,Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ha.le).trans ?_
  rw [norm_smul,Real.norm_eq_abs,he,mul_one,i.norm_map]
  obtain ⟨h₁,h₂⟩ := hlip x hx y hy
  have hh := mul_le_mul_of_nonneg_left hbase (show 0 ≤ 786 * ε by positivity)
  rw [dist_eq_norm] at hh
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) ha.le).trans
    (by linarith only [hh])

end RemovableSingularityLean.OneSidedCurvature
