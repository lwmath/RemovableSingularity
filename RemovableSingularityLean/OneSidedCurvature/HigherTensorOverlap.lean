/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherSurface
public import RemovableSingularityLean.OneSidedCurvature.HigherConnection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# The centered curvature tensor on a chart overlap

§4. A change of tangent frame acts by orthogonal
conjugation. Reversing the normal reverses both the shape matrix and
the mixed trace, so the centered tensor acquires the same sign.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace Set Metric Filter Topology LocalGeometry FiniteGenus RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

variable {F : E3 → E3 → ℝ} {ε : ℝ} {X₁ X₂ N₁ N₂ : Plane → E3}
    {Q₁ Q₂ : E3 →L[ℝ] Plane} {E₁ E₂ : Fin 2 → Plane → E3}

private theorem overlap_shape {P : Mat} {y z : Plane}
    (hE : ∀ i, E₂ i z = ∑ j, P i j • E₁ j y)
    (hd : ∀ i, D N₂ z (Q₂ (E₁ i y)) = ε • D N₁ y (Q₁ (E₁ i y))) :
    higherChartShape Q₂ N₂ E₂ z = ε • (P * higherChartShape Q₁ N₁ E₁ y * P.transpose) := by
  ext i j
  change ⟪D N₂ z (Q₂ (E₂ i z)), E₂ j z⟫ = _
  rw [hE i, hE j]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, higherChartShape,
    Matrix.of_apply, Fin.sum_univ_two, map_add, map_smul, hd, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  ring

private theorem overlap_parity {x n : E3}
    (hh : ∀ y ∈ U, ∀ z : E3, F y (-z) = F y z) (hx : x ∈ U)
    (hε : ε = 1 ∨ ε = -1) (u : Fin 2 → E3) :
    frameHessian (F x) (ε • n) u = frameHessian (F x) n u ∧
      mixedNormalTrace F x (ε • n) = ε * mixedNormalTrace F x n := by
  rcases hε with rfl | rfl
  · simp
  obtain ⟨hP,hH⟩ := higher_normal_reversal
    ((isOpen_ball.eventually_mem hx).mono fun y hy => hh y hy) n
  simp [frameHessian, hP, hH]

private theorem overlap_tensor_smul (ε : ℝ) (P A : Mat) (h : ℝ) :
    higherTensor P (ε • A) (ε * h) = ε • higherTensor P A h := by
  rw [higherTensor, higherTensor, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul,
    mul_div_assoc]

/-- The transition of the centered tensor with the same constant sign as the
normal fields. The matrix of inner products is C¹ and orthogonal, with no
orientation restriction on the two charts. -/
theorem higher_tensor_overlap {W : Set Plane} {Φ : Plane → Plane}
    (hh : ∀ x ∈ U, ∀ z : E3, F x (-z) = F x z) (hW : IsOpen W)
    (hε : ε = 1 ∨ ε = -1)
    (hΦ : ∀ y ∈ W, ContDiffAt ℝ 1 Φ y ∧ X₂ (Φ y) = X₁ y ∧
      D Φ y = Q₂.comp (D X₁ y) ∧ N₂ (Φ y) = ε • N₁ y)
    (h₁ : ∀ y ∈ W, X₁ y ∈ U ∧ ContDiffAt ℝ 1 N₁ y ∧ ‖N₁ y‖ = 1 ∧
      (∀ i, ContDiffAt ℝ 1 (E₁ i) y) ∧ Orthonormal ℝ (fun i => E₁ i y) ∧
      (∀ i, ⟪N₁ y,E₁ i y⟫ = 0) ∧ (∀ i, D X₁ y (Q₁ (E₁ i y)) = E₁ i y))
    (h₂ : ∀ y ∈ W, ContDiffAt ℝ 1 N₂ (Φ y) ∧ (∀ i, ContDiffAt ℝ 1 (E₂ i) (Φ y)) ∧
      Orthonormal ℝ (fun i => E₂ i (Φ y)) ∧ (∀ i, ⟪N₂ (Φ y),E₂ i (Φ y)⟫ = 0)) :
    let T₁ := fun y => higherTensor (frameHessian (F (X₁ y)) (N₁ y) (fun i => E₁ i y))
      (higherChartShape Q₁ N₁ E₁ y) (mixedNormalTrace F (X₁ y) (N₁ y))
    let T₂ := fun y => higherTensor (frameHessian (F (X₂ y)) (N₂ y) (fun i => E₂ i y))
      (higherChartShape Q₂ N₂ E₂ y) (mixedNormalTrace F (X₂ y) (N₂ y))
    let P := fun y => Matrix.of fun i j => ⟪E₂ i (Φ y),E₁ j y⟫
    ∀ y ∈ W, (∀ i j, ContDiffAt ℝ 1 (fun z => P z i j) y) ∧
      P y * (P y).transpose = 1 ∧ (P y).transpose * P y = 1 ∧
      (∀ i, E₂ i (Φ y) = ∑ j, P y i j • E₁ j y) ∧
      T₂ (Φ y) = ε • (P y * T₁ y * (P y).transpose) := by
  intro T₁ T₂ P y hy
  obtain ⟨hc,hx,hD,hN⟩ := hΦ y hy
  obtain ⟨hyU,hd₁,hn,hE₁,he₁,ht₁,hQ⟩ := h₁ y hy
  obtain ⟨hd₂,hE₂,he₂,ht₂⟩ := h₂ y hy
  have ht (i) : ⟪N₁ y,E₂ i (Φ y)⟫ = 0 := by
    have h := ht₂ i
    rw [hN, real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left (by rcases hε with rfl | rfl <;> simp)
  have he (i) : E₂ i (Φ y) = ∑ j, P y i j • E₁ j y :=
    (jo_tangent_expansion hn he₁ ht₁ (ht i)).symm
  obtain ⟨hp,hp',hP⟩ := higher_hessian_change hn he₁ ht₁ he₂ ht (F (X₁ y))
  refine ⟨fun i j => ((hE₂ i).comp y hc).inner ℝ (hE₁ j),hp,hp',he,?_⟩
  have hd : (D N₂ (Φ y)).comp (D Φ y) = ε • D N₁ y := by
    have h := (hd₂.differentiableAt one_ne_zero).hasFDerivAt.comp y
      (hc.differentiableAt one_ne_zero).hasFDerivAt
    refine h.unique (((hd₁.differentiableAt one_ne_zero).hasFDerivAt.const_smul
      ε).congr_of_eventuallyEq ?_)
    exact (hW.eventually_mem hy).mono fun z hz => (hΦ z hz).2.2.2
  have hd' (i) : D N₂ (Φ y) (Q₂ (E₁ i y)) = ε • D N₁ y (Q₁ (E₁ i y)) := by
    have h := DFunLike.congr_fun hd (Q₁ (E₁ i y))
    rwa [ContinuousLinearMap.comp_apply, hD, ContinuousLinearMap.comp_apply, hQ, smul_apply] at h
  obtain ⟨hess,htrace⟩ := overlap_parity (n := N₁ y) hh hyU hε (fun i => E₂ i (Φ y))
  unfold T₂ T₁
  rw [hx, hN, hess, htrace, hP, overlap_shape he hd', overlap_tensor_smul,
    higherTensor_change hp hp']

end RemovableSingularityLean.OneSidedCurvature
