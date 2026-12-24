/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVAreaImage
public import RemovableSingularityLean.LocalGeometry.SFBase
public import RemovableSingularityLean.Foundations.PlaneVariation
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.NormNum

/-!
# Tangent planes in the multiplicity-one varifold

§2. The tangent plane of an embedded surface is the range
of every immersed local parametrization. The ambient plane Jacobian
therefore multiplies its area density. A local inverse transports the
defining equation and identifies the density on the image surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Bundle
open scoped Bundle ContDiff Manifold Topology ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)
local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    {S : Set N} {f : Plane → N} {a : Plane} {x : N} {φ ψ : N → N}

/-- Tangential Jacobian on the surface, using its chosen extension away from S. -/
@[expose] noncomputable def sfWeight (hs : embedded_surface S) (φ : N → N) (x : N) : ℝ≥0∞ :=
  ENNReal.ofReal (avJac φ (sfGauss hs x))

theorem sf_patch_range (hs : embedded_surface S)
    (hf : ContMDiffAt I₂ I₃ 1 f a) (hi : Function.Injective (mfderiv I₂ I₃ f a))
    (h : ∀ᶠ u in 𝓝 a, f u ∈ S) :
    (mfderiv I₂ I₃ f a).toLinearMap.range = (hs.tangentPlane (f a) h.self_of_nhds).val := by
  obtain ⟨g,hg⟩ := hs (f a) h.self_of_nhds
  have hg' : defines_surface_at 1 g S (f a) := ⟨hg.1.of_le (by norm_num),hg.2⟩
  have he : g ∘ f =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [h,hf.continuousAt.eventually hg.2.2] with u hu he'
    exact he'.mp hu
  rw [hs.tangentPlane_eq h.self_of_nhds hg']
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v,rfl⟩
    change mfderiv I₃ I₁ g (f a) (mfderiv I₂ I₃ f a v) = 0
    rw [← mfderiv_comp_apply a (hg'.1.mdifferentiableAt (by norm_num))
      (hf.mdifferentiableAt one_ne_zero),he.mfderiv_eq,mfderiv_const]
    rfl
  · exact (LinearMap.finrank_range_of_inj (f := (mfderiv I₂ I₃ f a).toLinearMap) hi).trans
      (finrank_euclideanSpace_fin.trans hg'.plane.property.symm)

/-- The transported tangent plane can be computed with any regular C¹
equation of the image surface. -/
theorem sf_image_tangent (hs : embedded_surface S) (hx : x ∈ S)
    (hi : Function.Injective φ) (hφ : ContMDiffAt I₃ I₃ 1 φ x)
    (hψ : ContMDiffAt I₃ I₃ 1 ψ (φ x)) (hr : ∀ᶠ z in 𝓝 (φ x), φ (ψ z) = z)
    (hb : Function.Bijective (mfderiv I₃ I₃ φ x))
    {r : N → ℝ} (hd' : defines_surface_at 1 r (φ '' S) (φ x)) :
    avImage φ ⟨x,hs.tangentPlane x hx⟩ = ⟨φ x,hd'.plane⟩ := by
  obtain ⟨g,hg⟩ := hs x hx
  have hg' : defines_surface_at 1 g S x := ⟨hg.1.of_le (by norm_num),hg.2⟩
  obtain ⟨hd,hker⟩ := hg'.image_of_local_inverse hi hφ hψ hr
  have hp : avImage φ ⟨x,hs.tangentPlane x hx⟩ = ⟨φ x,hd.plane⟩ := by
    rw [avImage,dite_eq_left hb]
    apply congrArg (AVPlane.mk (φ x))
    apply Subtype.ext
    rw [hs.tangentPlane_eq hx hg']
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (hker u).mpr hu
    · obtain ⟨u,rfl⟩ := hb.2 v
      exact fun hu => ⟨u,(hker u).mp hu,rfl⟩
  rw [hp]
  exact congrArg (AVPlane.mk (φ x)) (Subtype.ext (hd.ker_eq hd' (mem_image_of_mem φ hx)))

theorem sf_image_plane (hs : embedded_surface S) (hx : x ∈ S)
    (hi : Function.Injective φ) (hφ : ContMDiffAt I₃ I₃ 1 φ x)
    (hψ : ContMDiffAt I₃ I₃ 1 ψ (φ x)) (hr : ∀ᶠ z in 𝓝 (φ x), φ (ψ z) = z)
    (hb : Function.Bijective (mfderiv I₃ I₃ φ x))
    (hs' : embedded_surface (φ '' S)) :
    avImage φ (sfGauss hs x) = sfGauss hs' (φ x) := by
  have hx' := mem_image_of_mem φ hx
  obtain ⟨r,hrr⟩ := hs' (φ x) hx'
  have hr' : defines_surface_at 1 r (φ '' S) (φ x) := ⟨hrr.1.of_le (by norm_num),hrr.2⟩
  rw [sf_gauss hs hx,sf_gauss hs' hx',hs'.tangentPlane_eq hx' hr']
  exact sf_image_tangent hs hx hi hφ hψ hr hb hr'

theorem sf_image_density {G : (x : N) → TangentSpace I₃ x → ℝ} {F : (x : N) → PlaneAt x → ℝ}
    (he : extends_plane_integrand G F) (hs : embedded_surface S) (hx : x ∈ S)
    (hi : Function.Injective φ) (hφ : ContMDiffAt I₃ I₃ 1 φ x)
    (hψ : ContMDiffAt I₃ I₃ 1 ψ (φ x)) (hr : ∀ᶠ z in 𝓝 (φ x), φ (ψ z) = z)
    (hb : Function.Bijective (mfderiv I₃ I₃ φ x)) :
    let P := avImage φ ⟨x,hs.tangentPlane x hx⟩
    surface_density G (φ '' S) (φ x) (F P.base P.plane) := by
  obtain ⟨g,hg⟩ := hs x hx
  have hg' : defines_surface_at 1 g S x := ⟨hg.1.of_le (by norm_num),hg.2⟩
  obtain ⟨hd,_⟩ := hg'.image_of_local_inverse hi hφ hψ hr
  rw [he.surface_density_iff (mem_image_of_mem φ hx) hd,
    sf_image_tangent hs hx hi hφ hψ hr hb hd]

end RemovableSingularityLean.LocalGeometry
