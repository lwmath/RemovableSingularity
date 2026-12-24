/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFTangent
public import RemovableSingularityLean.LocalGeometry.SFAreaJacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Composition of area densities

§2. The Jacobian of the deformation along the tangent plane
multiplies the initial coordinate area density.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Bundle MeasureTheory
open scoped Bundle ContDiff Manifold Topology ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)
local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    {S : Set N} {f : Plane → N} {k : Set Plane} {a : Plane} {φ : N → N}

theorem sf_jac_comp (hs : embedded_surface S)
    (hf : ContMDiffAt I₂ I₃ 1 f a) (hi : Function.Injective (mfderiv I₂ I₃ f a))
    (h : ∀ᶠ u in 𝓝 a, f u ∈ S) (hc : ContMDiff I₃ I₃ 1 φ) :
    sfJac (φ ∘ f) a =
      avJac φ ⟨f a,hs.tangentPlane (f a) h.self_of_nhds⟩ * sfJac f a := by
  unfold sfJac
  rw [mfderiv_comp a (hc.mdifferentiable one_ne_zero _) (hf.mdifferentiableAt one_ne_zero)]
  have he := LinearMap.normDet_comp (mfderiv I₂ I₃ f a).toLinearMap
    (mfderiv I₃ I₃ φ (f a)).toLinearMap
  refine he.trans (congrArg (fun P : Submodule ℝ (TangentSpace I₃ (f a)) =>
    ((mfderiv I₃ I₃ φ (f a)).toLinearMap.domRestrict P).normDet *
      (mfderiv I₂ I₃ f a).toLinearMap.normDet) (sf_patch_range hs hf hi h))

variable [IsManifold I₃ ∞ N]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

theorem sf_weighted_param_area (hs : embedded_surface S)
    (hk : MeasurableSet k) (hf : ∀ a ∈ k, ContMDiffAt I₂ I₃ 1 f a)
    (hd : ∀ a ∈ k, Function.Injective (mfderiv I₂ I₃ f a))
    (hsub : ∀ a ∈ k, ∀ᶠ u in 𝓝 a, f u ∈ S)
    (hφ : ContMDiff I₃ I₃ 1 φ) (hCt : ContinuousOn (sfWeight hs φ) S) :
    ((sfParamArea f).restrict k).withDensity (sfWeight hs φ ∘ f) =
      (sfParamArea (φ ∘ f)).restrict k := by
  have hc : ContinuousOn f k := fun a hx => (hf a hx).continuousAt.continuousWithinAt
  have hj : ContinuousOn (sfJac f) k := fun a hx =>
    (continuousAt_sfJac (hf a hx)).continuousWithinAt
  have hJ : AEMeasurable (fun a => ENNReal.ofReal (sfJac f a))
      ((surfaceMeasure Plane).restrict k) := (hj.aemeasurable hk).ennreal_ofReal
  have hq : AEMeasurable (sfWeight hs φ ∘ f) ((surfaceMeasure Plane).restrict k) :=
    (hCt.comp hc (fun a ha => (hsub a ha).self_of_nhds)).aemeasurable hk
  rw [sfParamArea,sfParamArea,restrict_withDensity hk,restrict_withDensity hk,
    ← withDensity_mul₀ hJ hq]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hk] with a hx
  rw [Pi.mul_apply,Function.comp_apply,sfWeight,sf_gauss hs (hsub a hx).self_of_nhds,
    sf_jac_comp hs (hf a hx) (hd a hx) (hsub a hx) hφ,mul_comm _ (sfJac f a),
    ENNReal.ofReal_mul (sfJac_nonneg _ _)]

/-- Weights on the image can be pulled back before the pushforward.
Only measurability for the measures actually being integrated is used. -/
theorem sf_withDensity_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} {w : β → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hw : AEMeasurable w (μ.map f)) :
    (μ.map f).withDensity w = Measure.map f (μ.withDensity (w ∘ f)) := by
  ext s hs
  rw [withDensity_apply _ hs,Measure.restrict_map_of_aemeasurable hf hs,
    lintegral_map' ?_ hf.restrict,Measure.map_apply_of_aemeasurable
      (hf.mono_ac (withDensity_absolutelyContinuous _ _)) hs]
  · exact (withDensity_apply₀ (w ∘ f) (hf.nullMeasurable hs)).symm
  · rw [← Measure.restrict_map_of_aemeasurable hf hs]
    exact hw.restrict

end RemovableSingularityLean.LocalGeometry
