/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapChart
public import RemovableSingularityLean.LocalGeometry.LogGapFrame
public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Jacobian and normal of a normal graph

§2. Compute the differential of a variable-height graph
in an orthonormal frame. The norm of the area vector in `normalL` is the
Jacobian relative to the base, and the vector annihilates both graph
directions. The computation works even if the offset matrix is singular.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Matrix
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem cofactor_inner (B : Shape) (ξ v : Plane) :
    ⟪gapFrameCofactor B ξ, B.toEuclideanLin v⟫ = B.det * ⟪ξ, v⟫ := by
  change ⟪B.adjugateᵀ.toEuclideanLin ξ, B.toEuclideanLin v⟫ = _
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]
  change ⟪ξ, (B.adjugate.toLpLin 2 2 ∘ₗ B.toLpLin 2 2) v⟫ = _
  rw [← toLpLin_mul_same, adjugate_mul, map_smul, toLpLin_one,
    LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right]

private theorem gram_det (B : Shape) (ξ : Plane) :
    (Matrix.of fun j k => B 0 j * B 0 k + B 1 j * B 1 k + ξ j * ξ k).det =
      B.det ^ 2 + ‖gapFrameCofactor B ξ‖ ^ 2 := by
  change _ = B.det ^ 2 + ‖B.adjugateᵀ.toLpLin 2 2 ξ‖ ^ 2
  rw [Matrix.det_fin_two, Matrix.det_fin_two, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.adjugate_fin_two]
  simp only [of_apply, mulVec, dotProduct, transpose_apply, Fin.sum_univ_two, cons_val_zero,
    cons_val_one, cons_val_fin_one]
  ring

private theorem graph_frame {n : W} {i : Plane →ₗᵢ[ℝ] W} {B : Shape} {ξ : Plane}
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (D : Plane →ₗ[ℝ] W) (hD : ∀ v, D v = i (B.toEuclideanLin v) + ⟪ξ, v⟫ • n) :
    D.normDet = ‖B.det • n - i (gapFrameCofactor B ξ)‖ ∧
      ∀ v, ⟪B.det • n - i (gapFrameCofactor B ξ), D v⟫ = 0 := by
  have hi' (v : Plane) : ⟪i v, n⟫ = 0 := (real_inner_comm _ _).trans (hi v)
  constructor
  · have hinner (v w : Plane) : ⟪D v, D w⟫ =
        ⟪B.toEuclideanLin v, B.toEuclideanLin w⟫ + ⟪ξ, v⟫ * ⟪ξ, w⟫ := by
      rw [hD, hD, inner_add_left, inner_add_right, inner_add_right, i.inner_map_map,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, hi, hi', real_inner_self_eq_norm_sq, hn]
      ring
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hcol (j k : Fin 2) : B.toEuclideanLin (b j) k = B k j := by
      change B.toLpLin 2 2 (EuclideanSpace.basisFun (Fin 2) ℝ j) k = _
      rw [toLpLin_apply, EuclideanSpace.basisFun_apply, PiLp.ofLp_single, mulVec_single_one]
      rfl
    have hgram : Matrix.gram ℝ (fun j => D (b j)) =
        Matrix.of fun j k => B 0 j * B 0 k + B 1 j * B 1 k + ξ j * ξ k := by
      ext j k
      rw [Matrix.gram_apply, hinner, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Real.inner_apply, hcol, show ∀ j, ⟪ξ, b j⟫ = ξ j from
        EuclideanSpace.inner_basisFun_real _ ξ, Matrix.of_apply]
    have hsq : D.normDet ^ 2 = (Matrix.gram ℝ (fun j => D (b j))).det :=
      D.normDet_sq_eq_det_gram b
    rw [← sq_eq_sq₀ D.normDet_nonneg (norm_nonneg _), hsq, hgram, gram_det,
      norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, hi, mul_zero, mul_zero, sub_zero, i.norm_map]
  · intro v
    rw [hD, inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      i.inner_map_map, hi, hi', real_inner_self_eq_norm_sq, hn, cofactor_inner]
    ring

/-- For a height function over a parametrized surface, the norm of the
cofactor normal multiplies the base Jacobian to give the graph Jacobian. -/
theorem gap_graph_jacobian {X n : Plane → W} {z : Plane → ℝ} {x : Plane}
    {i : Plane →ₗᵢ[ℝ] W} {e : Plane ≃L[ℝ] Plane} {A : Shape}
    (hn : ‖n x‖ = 1) (hi : ∀ v, ⟪n x, i v⟫ = 0)
    (hX : HasFDerivAt X (i.toContinuousLinearMap.comp e.toContinuousLinearMap) x)
    (hdn : HasFDerivAt n (i.toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp e.toContinuousLinearMap)) x)
    (hz : DifferentiableAt ℝ z x) :
    let f := fun y => X y + z y • n y
    let ξ := gapRaise e.symm (fderiv ℝ z x)
    let B := 1 + z x • A
    let q := B.det • n x - i (gapFrameCofactor B ξ)
    (fderiv ℝ f x).toLinearMap.normDet = ‖q‖ * (fderiv ℝ X x).toLinearMap.normDet ∧
      ∀ v, ⟪q, fderiv ℝ f x v⟫ = 0 := by
  intro f ξ B q
  let D := (fderiv ℝ f x).toLinearMap.comp e.symm.toContinuousLinearMap.toLinearMap
  have hD (v : Plane) : D v = i (B.toEuclideanLin v) + ⟪ξ, v⟫ • n x := by
    change fderiv ℝ (fun y => X y + z y • n y) x (e.symm v) = _
    rw [(hX.fun_add (hz.hasFDerivAt.fun_smul hdn)).fderiv]
    change i (e (e.symm v)) + (z x • i (A.toEuclideanLin (e (e.symm v))) +
      fderiv ℝ z x (e.symm v) • n x) = i ((1 + z x • A).toEuclideanLin v) +
      ⟪gapRaise e.symm (fderiv ℝ z x), v⟫ • n x
    rw [inner_gapRaise, e.apply_symm_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_smul, add_assoc]
    change _ = i ((1 : Shape).toLpLin 2 2 v) + _
    rw [toLpLin_one, LinearMap.id_apply]
  obtain ⟨hJ, hN⟩ := graph_frame hn hi D hD
  have hcomp : (fderiv ℝ f x).toLinearMap = D.comp e.toContinuousLinearMap.toLinearMap := by
    ext v
    change fderiv ℝ f x v = fderiv ℝ f x (e.symm (e v))
    rw [e.symm_apply_apply]
  constructor
  · rw [hcomp, hX.fderiv]
    change (D.comp e.toContinuousLinearMap.toLinearMap).normDet =
      ‖q‖ * (i.toLinearMap.comp e.toContinuousLinearMap.toLinearMap).normDet
    rw [LinearMap.normDet_comp_of_finrank_eq _ D rfl,
      LinearMap.normDet_comp_of_finrank_eq _ i.toLinearMap rfl,
      i.normDet_eq_one, one_mul, hJ]
  · intro v
    change ⟪q, (fderiv ℝ f x).toLinearMap v⟫ = 0
    rw [hcomp]
    exact hN (e v)

end RemovableSingularityLean.LocalGeometry
