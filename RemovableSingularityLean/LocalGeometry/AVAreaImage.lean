/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVAreaPlane
public import RemovableSingularityLean.LocalGeometry.AVBundle
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The image of an unoriented plane

§2. On the invertible locus the map on planes is the actual
image under the spatial differential. The Jacobian uses the restriction of
the differential to the original two-plane. The transported energy absorbs
this Jacobian by one-homogeneity of the extension.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped InnerProductSpace RealInnerProductSpace

open Bundle NormedSpace
open scoped Bundle ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

/-- The spatial differential applied to the plane. Only its values for
invertible differentials are used. -/
@[expose] noncomputable def avImage (φ : N → N) (P : AVPlane N) : AVPlane N := by
  classical
  let L := mfderiv I₃ I₃ φ P.base
  exact if hi : Function.Bijective L then
    ⟨φ P.base, P.plane.val.map L.toLinearMap,
      ((LinearEquiv.ofBijective L.toLinearMap hi).finrank_map_eq P.plane.val).trans
        P.plane.property⟩
  else P

/-- Two-dimensional Jacobian along the plane. -/
@[expose] noncomputable def avJac (φ : N → N) (P : AVPlane N) : ℝ :=
  ((mfderiv I₃ I₃ φ P.base).toLinearMap.domRestrict P.plane.val).normDet

theorem avJac_nonneg (φ : N → N) (P : AVPlane N) : 0 ≤ avJac φ P :=
  LinearMap.normDet_nonneg _

theorem avImage_base (φ : N → N) (P : AVPlane N)
    (hi : Function.Bijective (mfderiv I₃ I₃ φ P.base)) :
    (avImage φ P).base = φ P.base := by
  simp only [avImage, dite_eq_left hi]

theorem av_image_forget (φ : N → N) (p : AVUnit N)
    (hi : Function.Bijective (mfderiv I₃ I₃ φ p.val.1)) :
    avImage φ (avForget p) = avForget
      ⟨⟨φ p.val.1,normalize (avArea (mfderiv I₃ I₃ φ p.val.1) p.val.2)⟩,
        norm_normalize (avArea_ne_zero hi p.property)⟩ := by
  have hi' : Function.Bijective (mfderiv I₃ I₃ φ (avForget p).base) := hi
  rw [avImage, dite_eq_left hi']
  obtain ⟨⟨x,n⟩,hn⟩ := p
  let L := mfderiv I₃ I₃ φ x
  let q := avArea L n
  have hq : ‖normalize q‖ = 1 := norm_normalize (avArea_ne_zero hi hn)
  change Function.Bijective L at hi
  have hP : ((normalPlane x n hn).val.map L.toLinearMap) =
      (normalPlane (φ x) (normalize q) hq).val := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v,hv,rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      change ⟪‖avArea L n‖⁻¹ • avArea L n,L v⟫ = 0
      rw [real_inner_smul_left, avArea_orthogonal hi
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv), mul_zero]
    · exact (((LinearEquiv.ofBijective L.toLinearMap hi).finrank_map_eq _).trans
        (normalPlane x n hn).property).trans (normalPlane (φ x) (normalize q) hq).property.symm
  apply congrArg (AVPlane.mk (φ x))
  apply Subtype.ext
  exact hP

theorem avJac_forget (φ : N → N) (p : AVUnit N)
    (hi : Function.Bijective (mfderiv I₃ I₃ φ p.val.1)) :
    avJac φ (avForget p) = ‖avArea (mfderiv I₃ I₃ φ p.val.1) p.val.2‖ :=
  (avArea_norm (tangent_dimension p.val.1) hi p.property).symm

theorem av_image_energy {G : (x : N) → TangentSpace I₃ x → ℝ} {F : (x : N) → PlaneAt x → ℝ}
    (he : extends_plane_integrand G F) (φ : N → N) (P : AVPlane N)
    (hi : Function.Bijective (mfderiv I₃ I₃ φ P.base)) :
    avJac φ P * F (avImage φ P).base (avImage φ P).plane =
      G (φ P.base) (avArea (mfderiv I₃ I₃ φ P.base) (avRep P).val.2) := by
  have hm := av_image_forget φ (avRep P) hi
  rw [av_forget_rep] at hm
  let L := mfderiv I₃ I₃ φ P.base
  let n : TangentSpace I₃ P.base := (avRep P).val.2
  have hn : ‖n‖ = 1 := (avRep P).property
  have hj : ‖avArea L n‖ = avJac φ P := by
    have hj' := avJac_forget φ (avRep P) hi
    rw [av_forget_rep] at hj'
    exact hj'.symm
  have h := he (φ P.base) (normalize (avArea L n))
    (norm_normalize (avArea_ne_zero hi hn)) ‖avArea L n‖
  rw [norm_smul_normalize, abs_of_nonneg (norm_nonneg _), hj] at h
  rw [hm]
  exact h.symm

end RemovableSingularityLean.LocalGeometry
