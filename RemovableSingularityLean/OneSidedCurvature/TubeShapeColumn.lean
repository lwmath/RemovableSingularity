/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.OneSidedCurvature.TubeWallCurvature

/-!
# Signed shape operator at a graph center

§2 and §6. Apply the two tangent projections to the defining
Hessian. The choice of the base normal gives one common sign for all
columns of the shape operator.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace

local notation "D" => fderiv ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_shape_column {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u) :
    let p := c + a • (i 0 + u 0 • e)
    let P := i.toContinuousLinearMap.adjoint
    let N := e - i (gradient u 0)
    let n := NormedSpace.normalize N
    let B := gapTangentialShape T (gapBaseNormal T p) p
    ∃ A : E3 →L[ℝ] E3,
      (∀ w, A w = -i ((toDual ℝ Plane).symm (D (D u) 0 (a⁻¹ • P w)))) ∧
      ((∀ w, B w = ‖N‖⁻¹ • svProj n (A (svProj n w))) ∨
       (∀ w, B w = -(‖N‖⁻¹ • svProj n (A (svProj n w))))) := by
  intro p P N n B
  let R := fun z => a⁻¹ • P (z - c)
  let h := fun z => ⟪e,z - c⟫ - a * u (R z)
  have h0 : (0 : Plane) ∈ ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨hr,hz⟩ := tube_wall_zero_set (q := c) (v := u) he hi ha hu.2.2 0 h0
  change R p = 0 at hr
  obtain ⟨hc,hn,hg,hd⟩ := tube_wall_defining_jet (q := c) (x := p) (v := u) he hi ha
    (by change ContDiffAt ℝ 2 u (R p); rw [hr]; exact hu.1 _ h0)
  change gradient h p = e - i (gradient u (R p)) at hg
  change ∀ w, D (gradient h) p w = -i ((toDual ℝ Plane).symm (D (D u) (R p) (a⁻¹ • P w))) at hd
  rw [hr] at hd hg
  refine ⟨D (gradient h) p,hd,?_⟩
  have hne : gradient h p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hn)
  have hh : defines_surface_at 2 h T p := by
    refine ⟨hc.contMDiffAt,?_,hz⟩
    rw [mfderiv_eq_fderiv]
    intro heq
    change D h p = 0 at heq
    exact hne (by rw [gradient,heq,map_zero])
  have hN : gradient h p = N := hg
  have hnormal : leafNormal h p = n := congrArg NormedSpace.normalize hN
  have hcol (w : E3) : D (leafNormal h) p (svProj (leafNormal h p) w) =
      ‖N‖⁻¹ • svProj n (D (gradient h) p (svProj n w)) := by
    rw [← hnormal,← hN,← (tube_shape_formula hc hne).2.2,
      inv_smul_smul₀ (norm_ne_zero_iff.mpr hne)]
  unfold B
  rcases tube_local_shape hT (hu.2.2 _ h0).1 hh with ⟨_,heq⟩ | ⟨_,heq⟩
  · left
    intro w
    rw [heq]
    exact hcol w
  right
  intro w
  rw [heq,neg_apply]
  exact congrArg Neg.neg (hcol w)

end RemovableSingularityLean.OneSidedCurvature
