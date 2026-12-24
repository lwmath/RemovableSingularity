/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVArea
public import RemovableSingularityLean.LocalGeometry.ChartPlane

/-!
# The tangential Jacobian of an ambient differential

§2. Precompose with a linear isometry from Euclidean three-space
to use the plane Jacobian identity in any pair of tangent spaces.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped InnerProductSpace RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {L : E →L[ℝ] F} {n : E}

theorem avArea_norm (hd : Module.finrank ℝ E = 3) (hL : Function.Bijective L) (hn : ‖n‖ = 1) :
    ‖avArea L n‖ = (L.toLinearMap.domRestrict (ℝ ∙ n)ᗮ).normDet := by
  let i : E3 ≃ₗᵢ[ℝ] E :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr.symm
  let T : E3 →L[ℝ] E := i.toContinuousLinearEquiv.toContinuousLinearMap
  let m := i.symm n
  have hm : ‖m‖ = 1 := (i.symm.norm_map _).trans hn
  have hmn : i m = n := i.apply_symm_apply _
  have hi : L.IsInvertible :=
    ⟨(LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv, rfl⟩
  have hA : Function.Bijective (L ∘L T) := hL.comp i.bijective
  have hB (z v : E3) : ⟪(L.inverse.adjoint ∘L T) z, (L ∘L T) v⟫ = ⟪z, v⟫ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      L.inverse.adjoint_inner_left, hi.inverse_apply_self]
    exact i.inner_map_map _ _
  have h := chart_plane_area hA hB hm
  let P := (ℝ ∙ m)ᗮ
  let j := i.toLinearIsometry.comp P.subtypeₗᵢ
  have hr : j.toLinearMap.range = (ℝ ∙ n)ᗮ := by
    ext x
    obtain ⟨v,rfl⟩ := i.surjective x
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      show ⟪n, i v⟫ = ⟪m, v⟫ from hmn ▸ i.inner_map_map m v]
    constructor
    · rintro ⟨u,hu⟩
      have hv : (u : E3) = v := i.injective hu
      exact hv ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
    · intro hv
      exact ⟨⟨v,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv⟩,rfl⟩
  change (L.toLinearMap ∘ₗ j.toLinearMap).normDet =
    (L.toLinearMap ∘ₗ i.toLinearIsometry.toLinearMap).normDet * ‖L.inverse.adjoint (i m)‖ at h
  have he := congrArg (fun Q : Submodule ℝ E => (L.toLinearMap.domRestrict Q).normDet) hr
  rw [LinearMap.normDet_comp, he, j.normDet_eq_one, mul_one,
    LinearMap.normDet_comp_of_finrank_eq _ _ i.toLinearEquiv.finrank_eq,
    i.toLinearIsometry.normDet_eq_one, mul_one, hmn] at h
  rw [avArea, norm_smul, Real.norm_eq_abs, abs_of_nonneg L.toLinearMap.normDet_nonneg, h]

end RemovableSingularityLean.LocalGeometry
