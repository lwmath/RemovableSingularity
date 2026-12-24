/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Ring

/-!
# Volume rate in a varying frame

§2. Compute the derivative of the determinant at the identity
by pairing a cofactor with a moving vector. Apply multiplicativity on
both sides of a metric to recover its change under a frame variation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Filter Set Topology RemovalCriteria
open scoped Bundle ContDiff Manifold RealInnerProductSpace

local notation "End₃" => E3 →L[ℝ] E3

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem av_spatial_trace (L : End₃) :
    (spatialMatrix L).trace = LinearMap.trace ℝ E3 L.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ b₃]
  rfl

private theorem av_trace_adjoint (L : End₃) :
    LinearMap.trace ℝ E3 L.adjoint.toLinearMap = LinearMap.trace ℝ E3 L.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ b₃, LinearMap.trace_eq_sum_inner _ b₃]
  apply Finset.sum_congr rfl
  intro i _
  exact (real_inner_comm _ _).trans (L.adjoint_inner_left _ _)

private theorem av_pair_det (M : End₃) :
    ⟪cofactorNormal M (b₃ 0), M (b₃ 0)⟫ = M.det := by
  rw [cofactorNormal_pair, real_inner_self_eq_norm_sq, (b₃).orthonormal.1, one_pow, mul_one,
    ContinuousLinearMap.det, ← LinearMap.det_toMatrix (b₃).toBasis]
  congr 1
  ext i j
  simp only [spatialMatrix, Matrix.of_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]

theorem av_det_differentiable : Differentiable ℝ (fun M : End₃ => M.det) := by
  have hc : ContDiff ℝ 1 (fun M : End₃ => cofactorNormal M (b₃ 0)) :=
    contDiff_cofactorNormal.comp (f := fun M : End₃ => (M, b₃ 0))
      (contDiff_id.prodMk contDiff_const)
  have he : ContDiff ℝ 1 (fun M : End₃ => M (b₃ 0)) :=
    (contDiff_id (E := End₃)).clm_apply contDiff_const
  simp_rw [← av_pair_det]
  exact (hc.inner ℝ he).differentiable one_ne_zero

private theorem av_initial (M : End₃) :
    ContinuousLinearMap.id ℝ E3 + (0 : ℝ) • M = ContinuousLinearMap.id ℝ E3 := by
  ext1 v
  rw [add_apply, smul_apply, zero_smul, add_zero]

private theorem av_det_identity (L : End₃) :
    HasDerivAt (fun t : ℝ => (ContinuousLinearMap.id ℝ E3 + t • L).det)
      (LinearMap.trace ℝ E3 L.toLinearMap) 0 := by
  let P (t : ℝ) := ContinuousLinearMap.id ℝ E3 + t • L
  have h₀ : P 0 = ContinuousLinearMap.id ℝ E3 := av_initial L
  have h : HasDerivAt P L 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const L).const_add
      (ContinuousLinearMap.id ℝ E3)
  have hc := (hasDerivAt_cofactorNormal h₀ h (b₃ 0)).inner ℝ
    (h.clm_apply (hasDerivAt_const _ (b₃ 0)))
  simp only [av_pair_det, h₀, cofactorNormal_id, ContinuousLinearMap.id_apply,
    map_zero, add_zero, cofactorRate_pair, real_inner_self_eq_norm_sq, (b₃).orthonormal.1,
    one_pow, mul_one, add_sub_cancel, av_spatial_trace] at hc
  exact hc

private theorem av_det_comp (M L : End₃) : (M ∘L L).det = M.det * L.det :=
  LinearMap.det_comp M.toLinearMap L.toLinearMap

theorem av_det_congruence (M L : End₃) :
    fderiv ℝ (fun g : End₃ => g.det) M (L.adjoint ∘L M + M ∘L L) =
      2 * M.det * LinearMap.trace ℝ E3 L.toLinearMap := by
  let P (A : End₃) (t : ℝ) := ContinuousLinearMap.id ℝ E3 + t • A
  have h (A : End₃) : HasDerivAt (P A) A 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const A).const_add
      (ContinuousLinearMap.id ℝ E3)
  have h₁ := (h L.adjoint).clm_comp ((hasDerivAt_const (0 : ℝ) M).clm_comp (h L))
  have h₂ := (av_det_differentiable _).hasFDerivAt.comp_hasDerivAt 0 h₁
  have h₃ := (av_det_identity L.adjoint).fun_mul
    ((av_det_identity L).const_mul M.det)
  simp only [Function.comp_def, av_det_comp, P, av_initial, zero_add,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h₂
  have hd := h₂.unique h₃
  rw [av_trace_adjoint] at hd
  have hid : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
  rw [hd]
  simp only [av_initial, hid]
  ring

end RemovableSingularityLean.LocalGeometry
