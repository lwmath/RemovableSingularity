/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith

/-!
# Shape matrix in a moving orthonormal frame

For §2, use the derivative of the oriented unit
normal with positive sign. Differentiating unit length proves that
this derivative takes values in the tangent plane.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace InnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {X n : Plane → Space} {s : Set Plane}
  {i : Plane → Plane →ₗᵢ[ℝ] Space} {e : Plane → Plane ≃L[ℝ] Plane}

/-- The derivative of the normal in the frame coordinates. -/
@[expose] noncomputable def gapShape (n : Plane → Space)
    (i : Plane → Plane →ₗᵢ[ℝ] Space) (e : Plane → Plane ≃L[ℝ] Plane) (x : Plane) : Shape :=
  Matrix.toEuclideanLin.symm
    (((ContinuousLinearMap.adjoint (i x).toContinuousLinearMap).comp
      ((fderiv ℝ n x).comp (e x).symm.toContinuousLinearMap)).toLinearMap)

/-- Each matrix coefficient pairs one tangent direction with the
derivative of the normal in the other direction. -/
theorem gapShape_entry (x : Plane) (a b : Fin 2) :
    let u := EuclideanSpace.basisFun (Fin 2) ℝ
    gapShape n i e x a b = ⟪i x (u a), fderiv ℝ n x ((e x).symm (u b))⟫ := by
  intro u
  rw [gapShape, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_symm,
    LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  exact ContinuousLinearMap.adjoint_inner_right (i x).toContinuousLinearMap _ _

/-- Continuity uses only C¹ regularity of the normal and continuous frames. -/
theorem continuousOn_gapShape (hs : IsOpen s) (hn : ContDiffOn ℝ 1 n s)
    (hi : ∀ v, ContinuousOn (fun x => i x v) s)
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s) :
    ContinuousOn (gapShape n i e) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro a b
  simp only [Set.domRestrict_apply, gapShape_entry]
  let u := EuclideanSpace.basisFun (Fin 2) ℝ
  exact continuousOn_iff_continuous_domRestrict.mp ((hi (u a)).inner
    ((hn.continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply (he (u b))))

private theorem gap_normal_deriv_perp {x : Plane} (hn : DifferentiableAt ℝ n x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (v : Plane) :
    ⟪n x, fderiv ℝ n x v⟫ = 0 := by
  have hc : (fun y => ⟪n y, n y⟫) =ᶠ[𝓝 x] Function.const Plane (1 : ℝ) := by
    filter_upwards [hunit] with y hy
    rw [real_inner_self_eq_norm_sq, hy, one_pow, Function.const_apply]
  have h := fderiv_inner_apply ℝ hn hn v
  rw [hc.fderiv_eq, fderiv_const, real_inner_comm (n x)] at h
  change (0 : ℝ) = _ at h
  linarith only [h]

/-- Recover the whole derivative. No normal component is lost under the adjoint. -/
theorem hasFDerivAt_gapShape {x : Plane} (hn : DifferentiableAt ℝ n x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hi : ∀ v, ⟪n x, i x v⟫ = 0)
    (e : Plane → Plane ≃L[ℝ] Plane) :
    HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (gapShape n i e x)).toContinuousLinearMap.comp
        (e x).toContinuousLinearMap)) x := by
  have hr : (i x).toContinuousLinearMap.range = (ℝ ∙ n x)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hi v)
    · let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
      have hn0 : n x ≠ 0 := norm_ne_zero_iff.mp (hunit.self_of_nhds ▸ one_ne_zero)
      exact (LinearMap.finrank_range_of_inj (f := (i x).toLinearMap) (i x).injective).trans
        (finrank_euclideanSpace_fin.trans
          (Submodule.finrank_orthogonal_span_singleton hn0).symm)
  refine hn.hasFDerivAt.congr_fderiv ?_
  rw [gapShape, LinearEquiv.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro v
  have hm : fderiv ℝ n x v ∈ (i x).toContinuousLinearMap.range := by
    rw [hr, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact gap_normal_deriv_perp hn hunit v
  change fderiv ℝ n x v = i x (ContinuousLinearMap.adjoint (i x).toContinuousLinearMap
    (fderiv ℝ n x ((e x).symm (e x v))))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨w, hw⟩ := hm
  rw [← hw]
  exact congrArg (i x) (DFunLike.congr_fun (i x).adjoint_comp_self w).symm

end RemovableSingularityLean.LocalGeometry
