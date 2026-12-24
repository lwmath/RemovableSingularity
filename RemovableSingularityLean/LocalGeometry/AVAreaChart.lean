/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVArea
public import RemovableSingularityLean.LocalGeometry.ChartIntegrand
public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
import Mathlib.Tactic.Ring

/-!
# Coordinate expression of the area vector

§2. Near the identity the coordinate differential has
positive determinant. The two chart volume factors convert the
transpose adjugate formula to the metric area vector.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped InnerProductSpace RealInnerProductSpace

open Bundle RemovalCriteria
open scoped Bundle ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, E3)

private theorem av_spatial_normDet {M : E3 →L[ℝ] E3}
    (hM : 0 < (spatialMatrix M).det) : M.toLinearMap.normDet = (spatialMatrix M).det := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [M.toLinearMap.normDet_eq_norm_det_toMatrix b b, Real.norm_eq_abs]
  have h : LinearMap.toMatrix b.toBasis b.toBasis M.toLinearMap = spatialMatrix M := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
    rfl
  rw [h, abs_of_pos hM]

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    {e : OpenPartialHomeomorph N E3} {y w : E3} {M : E3 →L[ℝ] E3}
    {L : TangentSpace I₃ (e.symm y) →L[ℝ] TangentSpace I₃ (e.symm w)}

theorem avArea_chart (he : ContMDiffOn I₃ I₃ ∞ e e.source)
    (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target) (hy : y ∈ e.target) (hw : w ∈ e.target)
    (hM : 0 < (spatialMatrix M).det) (h : ∀ v, L (chartLift e y v) = chartLift e w (M v)) :
    Function.Bijective L ∧ ∀ z, avArea L (chartNormal e y z) =
      (chartWeight e w / chartWeight e y) • chartNormal e w (cofactorNormal M z) := by
  have hi : Function.Injective M := by
    apply (LinearMap.ker_eq_bot (f := M.toLinearMap)).mp
    by_contra hn
    exact hM.ne' ((av_spatial_normDet hM).symm.trans
      (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hn))
  have hm : Function.Bijective M :=
    ⟨hi,(LinearMap.injective_iff_surjective (f := M.toLinearMap)).mp hi⟩
  have ha := chartLift_bijective he hs hy
  have hb := chartLift_bijective he hs hw
  have hL : Function.Bijective L := by
    constructor
    · intro a b hab
      obtain ⟨u,rfl⟩ := ha.2 a
      obtain ⟨v,rfl⟩ := ha.2 b
      rw [h,h] at hab
      exact congrArg _ (hi (hb.1 hab))
    · intro a
      obtain ⟨v,rfl⟩ := hb.2 a
      obtain ⟨u,rfl⟩ := hm.2 v
      exact ⟨_,h u⟩
  have hc : L.toLinearMap ∘ₗ (chartLift e y).toLinearMap =
      (chartLift e w).toLinearMap ∘ₗ M.toLinearMap := LinearMap.ext h
  have hd := congrArg LinearMap.normDet hc
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ (LinearEquiv.ofBijective _ ha).finrank_eq,
    LinearMap.normDet_comp_of_finrank_eq _ _ rfl, av_spatial_normDet hM] at hd
  have heq : L.toLinearMap.normDet =
      chartWeight e w * (spatialMatrix M).det / chartWeight e y :=
    (eq_div_iff (chartWeight_pos he hs hy).ne').mpr hd
  refine ⟨hL,fun z => ?_⟩
  apply ext_inner_right ℝ
  intro a
  obtain ⟨v,rfl⟩ := (hL.comp ha).2 a
  rw [Function.comp_apply, avArea_pair hL, h, real_inner_smul_left,
    inner_chartNormal_chartLift he hs hy, inner_chartNormal_chartLift he hs hw,
    cofactorNormal_pair, heq]
  ring

end RemovableSingularityLean.LocalGeometry
