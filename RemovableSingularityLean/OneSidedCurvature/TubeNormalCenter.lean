/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalShape
public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
import RemovableSingularityLean.OneSidedCurvature.TubeWallCurvature
import RemovableSingularityLean.RemovalCriteria.WhiteLift

/-!
# Curvature at a graph center with a possibly nonzero height

§6. Express the ambient defining Hessian
in terms of the scalar graph Hessian. This uses the same horizontal
projection for both centers. A zero first derivative on the base
makes the Hilbert–Schmidt estimate an equality there.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_normal_center {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u) :
    let p := c + a • (i 0 + u 0 • e)
    let P := i.toContinuousLinearMap.adjoint
    ∃ A : E3 →L[ℝ] E3,
      (∀ w, A w = -i ((toDual ℝ Plane).symm (D (D u) 0 (a⁻¹ • P w)))) ∧
      gapBaseCurvature T p ≤ Real.sqrt (∑ j : Fin 3, ‖A (b₃ j)‖ ^ 2) ∧
      (D u 0 = 0 → gapBaseCurvature T p = Real.sqrt (∑ j : Fin 3, ‖A (b₃ j)‖ ^ 2)) := by
  intro p P
  let R := fun z => a⁻¹ • P (z - c)
  let h := fun z => ⟪e,z - c⟫ - a * u (R z)
  have h0 : (0:Plane) ∈ ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨hr,hz⟩ := tube_wall_zero_set (q := c) (v := u) he hi ha hu.2.2 0 h0
  change R p = 0 at hr
  obtain ⟨hc,hn,hg,hd⟩ := tube_wall_defining_jet (q := c) (x := p) (v := u) he hi ha
    (by change ContDiffAt ℝ 2 u (R p); rw [hr]; exact hu.1 _ h0)
  change gradient h p = e - i (gradient u (R p)) at hg
  change ∀ w, D (gradient h) p w = -i ((toDual ℝ Plane).symm (D (D u) (R p) (a⁻¹ • P w))) at hd
  rw [hr] at hd hg
  obtain ⟨hupper,heq⟩ := tube_normal_shape (h := h) hT (hu.2.2 _ h0).1 hc hn hz
  refine ⟨D (gradient h) p,hd,hupper,?_⟩
  intro hdu
  have hge : gradient h p = e := by rw [hg,gradient,hdu,map_zero,map_zero,sub_zero]
  have hnorm : ‖gradient h p‖ = 1 := by rw [hge,he]
  have hne : leafNormal h p = e := by
    change NormedSpace.normalize (gradient h p) = e
    rw [NormedSpace.normalize_eq_self_of_norm_eq_one hnorm,hge]
  apply heq hnorm
  intro w
  have hPe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,map_zero,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self]
  have hpw : P (svProj e w) = P w := by
    change P (w - ⟪e,w⟫ • e) = P w
    rw [map_sub,map_smul,hPe,smul_zero,sub_zero]
  change svProj (leafNormal h p) (D (gradient h) p (svProj (leafNormal h p) w)) = D (gradient h) p w
  rw [hne,hd,hd,hpw]
  have heq' (z : Plane) : svProj e (-i z) = -i z := by
    change -i z - ⟪e,-i z⟫ • e = -i z
    rw [inner_neg_right,(hi _).mpr ⟨z,rfl⟩,neg_zero,zero_smul,sub_zero]
  exact heq' _

end RemovableSingularityLean.OneSidedCurvature
