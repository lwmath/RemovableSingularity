/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFTangentJacobian
import RemovableSingularityLean.LocalGeometry.SFArea

/-!
# Transport of surface measure on a compact patch

§2. The tangential area factor on the embedded surface pulls
back to the ratio of the two parametric area densities. Applying the
area formula before and after the deformation gives measure equality.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Bundle MeasureTheory
open scoped Bundle ContDiff Manifold Topology ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    {S : Set N} {f : Plane → N} {k : Set Plane} {φ : N → N}

variable [IsManifold I₃ ∞ N]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]

theorem sf_area_patch (hs : embedded_surface S)
    (hk : IsCompact k) (hi : InjOn f k) (hf : ∀ a ∈ k, ContMDiffAt I₂ I₃ 1 f a)
    (hd : ∀ a ∈ k, Function.Injective (mfderiv I₂ I₃ f a))
    (hsub : ∀ a ∈ k, ∀ᶠ u in 𝓝 a, f u ∈ S)
    (hφ : ContMDiff I₃ I₃ 1 φ) (hiφ : Function.Injective φ)
    (hJ : ∀ x, Function.Bijective (mfderiv I₃ I₃ φ x))
    (hCt : ContinuousOn (sfWeight hs φ) S) :
    Measure.map φ (((surfaceMeasure N).restrict (f '' k)).withDensity (sfWeight hs φ)) =
      (surfaceMeasure N).restrict (φ '' (f '' k)) := by
  have hc : ContinuousOn f k := fun a hx => (hf a hx).continuousAt.continuousWithinAt
  have hcf (a) (hx : a ∈ k) : ContMDiffAt I₂ I₃ 1 (φ ∘ f) a := hφ.contMDiffAt.comp a (hf _ hx)
  have hif : InjOn (φ ∘ f) k := fun _ hx _ hy he => hi hx hy (hiφ he)
  have hdf (a) (hx : a ∈ k) : Function.Injective (mfderiv I₂ I₃ (φ ∘ f) a) := by
    rw [mfderiv_comp _ (hφ.mdifferentiable one_ne_zero _) ((hf _ hx).mdifferentiableAt one_ne_zero)]
    exact (hJ (f a)).1.comp (hd _ hx)
  have hm := hk.measurableSet
  have hmap := sf_map_paramArea hk hi hf hd
  have hw : AEMeasurable (sfWeight hs φ) (Measure.map f ((sfParamArea f).restrict k)) := by
    rw [hmap]
    refine (hCt.mono ?_).aemeasurable (hk.image_of_continuousOn hc).measurableSet
    rintro _ ⟨a,ha,rfl⟩
    exact (hsub a ha).self_of_nhds
  have hmf : AEMeasurable f ((sfParamArea f).restrict k) := hc.aemeasurable hm
  have hmf' : AEMeasurable f ((sfParamArea (φ ∘ f)).restrict k) := hc.aemeasurable hm
  rw [← hmap,sf_withDensity_map hmf hw,sf_weighted_param_area hs hm hf hd hsub hφ hCt,
    hφ.continuous.measurable.aemeasurable.map_map_of_aemeasurable hmf',
    sf_map_paramArea hk hif hcf hdf,image_comp]

end RemovableSingularityLean.LocalGeometry
