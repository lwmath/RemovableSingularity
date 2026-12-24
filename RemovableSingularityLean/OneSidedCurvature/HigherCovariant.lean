/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherConnection
import Mathlib.Tactic.Ring

/-!
# Codazzi in a C¹ graph frame

§4. Project both tangent slots to the fixed base of the
graph. In the covariant derivative the two tangent connection terms
cancel. The correction from the normal part of the frame derivative
is symmetric in the first two slots by classical symmetry of the
second fundamental form.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Hess" => Fin 2 → Fin 2 → E3

variable {p : Plane} {N X : Plane → E3} {E : Fin 2 → Plane → E3} {Q : E3 →L[ℝ] Plane}

@[expose] noncomputable def higherShapePartial (Q : E3 →L[ℝ] Plane) (N : Plane → E3)
    (E : Fin 2 → Plane → E3) (p : Plane) (h : Hess) (k : Fin 2) : Mat :=
  Matrix.of fun i j =>
    ⟪∑ t, ((e).repr (Q (E i p)) t) • h t k, E j p⟫ +
      ⟪D N p (Q (D (E i) p (e k))), E j p⟫ +
      ⟪D N p (Q (E i p)), D (E j) p (e k)⟫

@[expose] noncomputable def higherCovariant (A : Mat) (dA : Fin 2 → Mat)
    (E : Fin 2 → Plane → E3) (p v : Plane) : Mat :=
  let Γ := higherConnection E p v
  (∑ k, ((e).repr v k) • dA k) - Γ * A - A * Γ.transpose

private theorem higher_expansion (T : Plane →L[ℝ] E3) (v : Plane) :
    (∑ k, ((e).repr v k) • T (e k)) = T v := by
  simp_rw [← map_smul, ← map_sum, (e).sum_repr]

private theorem higher_shape_direction (Q : E3 →L[ℝ] Plane) (N : Plane → E3)
    (E : Fin 2 → Plane → E3) (p : Plane) (h : Hess) (v : Plane) (i j : Fin 2) :
    (∑ k, ((e).repr v k) • higherShapePartial Q N E p h k) i j =
      ⟪∑ k, ((e).repr v k) • ∑ t, ((e).repr (Q (E i p)) t) • h t k, E j p⟫ +
      ⟪D N p (Q (D (E i) p v)), E j p⟫ +
      ⟪D N p (Q (E i p)), D (E j) p v⟫ := by
  conv_rhs =>
    rw [← higher_expansion (D (E i) p) v, ← higher_expansion (D (E j) p) v]
  simp only [higherShapePartial, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, mul_add, Finset.sum_add_distrib]

private theorem higher_shape_correct (hn : ∀ᶠ y in 𝓝 p, ‖N y‖ = 1)
    (hN : DifferentiableAt ℝ N p) (hd : ∀ i, DifferentiableAt ℝ (E i) p)
    (he : Orthonormal ℝ (fun i => E i p)) (ht : ∀ᶠ y in 𝓝 p, ∀ i, ⟪N y,E i y⟫ = 0)
    (Q : E3 →L[ℝ] Plane) (h : Hess) (v : Plane) (i j : Fin 2) :
    higherCovariant (higherChartShape Q N E p) (higherShapePartial Q N E p h) E p v i j =
      ⟪∑ k, ((e).repr v k) • ∑ t, ((e).repr (Q (E i p)) t) • h t k, E j p⟫ -
      ⟪D N p v,E i p⟫ * ⟪D N p (Q (N p)),E j p⟫ := by
  have hp := higher_frame_split hn.self_of_nhds hN hd he ht
  have hu : ⟪D N p (Q (E i p)),N p⟫ = 0 :=
    (real_inner_comm _ _).trans (jo_normal_tangent hN hn _)
  rw [higherCovariant, Matrix.sub_apply, Matrix.sub_apply, higher_shape_direction, hp v i, hp v j]
  simp only [higherChartShape, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    map_sub, map_add, map_smul, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hu, mul_zero, sub_zero, Fin.sum_univ_two]
  ring

theorem higher_shape_codazzi (hn : ∀ᶠ y in 𝓝 p, ‖N y‖ = 1)
    (hN : DifferentiableAt ℝ N p) (hd : ∀ i, DifferentiableAt ℝ (E i) p)
    (he : Orthonormal ℝ (fun i => E i p)) (ht : ∀ᶠ y in 𝓝 p, ∀ i, ⟪N y,E i y⟫ = 0)
    (hx : ContDiffAt ℝ 2 X p) (hxN : ∀ᶠ y in 𝓝 p, ∀ v, ⟪N y,D X y v⟫ = 0)
    (hq : ∀ i, D X p (Q (E i p)) = E i p) (h : Hess) (hs : ∀ i j, h i j = h j i)
    (m i j : Fin 2) :
    let A := higherChartShape Q N E p
    let dA := higherShapePartial Q N E p h
    higherCovariant A dA E p (Q (E m p)) i j = higherCovariant A dA E p (Q (E i p)) m j := by
  intro A dA
  have heq := jo_patch_symm hx hN hxN (Q (E m p)) (Q (E i p))
  rw [hq, hq] at heq
  unfold A dA
  rw [higher_shape_correct hn hN hd he ht, higher_shape_correct hn hN hd he ht, heq]
  congr 2
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by rw [mul_comm, hs]

end RemovableSingularityLean.OneSidedCurvature
