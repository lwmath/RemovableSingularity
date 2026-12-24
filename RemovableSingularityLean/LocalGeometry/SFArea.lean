/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFAreaCompare
public import RemovableSingularityLean.LocalGeometry.SFAreaCover
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Positivity

/-!
# Area of a regular Riemannian surface parametrization

§2. The intrinsic area conditional on a compact patch is exactly
the image of its weighted parameter measure. Both use the same normalized
Hausdorff measure, and injectivity gives multiplicity one.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Metric Filter Bundle
open scoped Topology ENNReal Bundle ContDiff Manifold RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  {f : Plane → N} {k : Set Plane} {a : Plane}

variable [IsManifold I₃ ∞ N]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]

private theorem sf_remove_factor {u v : ℝ≥0∞}
    (h : ∀ K : ℝ, 1 < K → u ≤ ENNReal.ofReal K ^ 5 * v) : u ≤ v := by
  have ht : Tendsto (fun K : ℝ => ENNReal.ofReal K ^ 5) (𝓝[>] 1) (𝓝 1) := by
    have h' := ENNReal.tendsto_ofReal
      (show Tendsto (fun K : ℝ => K) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds)
    simpa using ENNReal.Tendsto.pow (n := 5) h'
  have hl := ENNReal.Tendsto.mul_const (b := v) ht (Or.inl one_ne_zero)
  rw [one_mul] at hl
  exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun K hK => h K hK)

/-- Exact equality for each measurable piece, with no regularity needed
on its boundary. -/
theorem sf_area_image (hk : IsCompact k) (hinj : InjOn f k)
    (hf : ∀ a ∈ k, ContMDiffAt I₂ I₃ 1 f a)
    (hi : ∀ a ∈ k, Function.Injective (mfderiv I₂ I₃ f a))
    {s : Set Plane} (hs : MeasurableSet s) (hsk : s ⊆ k) :
    surfaceMeasure N (f '' s) = sfParamArea f s := by
  have hc : ContinuousOn f k := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hu (K : ℝ) (hK : 1 < K) : surfaceMeasure N (f '' s) ≤
      ENNReal.ofReal K ^ 5 * sfParamArea f s ∧
      sfParamArea f s ≤ ENNReal.ofReal K ^ 5 * surfaceMeasure N (f '' s) := by
    refine sf_area_cover hk hinj hc ?_ hs hsk
    intro x hx
    obtain ⟨U,ho,ha,hU⟩ := sf_area_compare (hf x hx) (hi x hx) hK
    exact ⟨U,ho,ha,fun t ht _ => hU t ht⟩
  exact le_antisymm (sf_remove_factor (fun K hK => (hu K hK).1))
    (sf_remove_factor (fun K hK => (hu K hK).2))

/-- Push the parameter area to the surface patch in the ambient manifold. -/
theorem sf_map_paramArea (hk : IsCompact k) (hinj : InjOn f k)
    (hf : ∀ a ∈ k, ContMDiffAt I₂ I₃ 1 f a)
    (hi : ∀ a ∈ k, Function.Injective (mfderiv I₂ I₃ f a)) :
    Measure.map f ((sfParamArea f).restrict k) = (surfaceMeasure N).restrict (f '' k) := by
  classical
  have hc : ContinuousOn f k := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hm := hk.measurableSet
  ext s hs
  have ht : MeasurableSet (f ⁻¹' s ∩ k) := by
    have hu := hc.measurable_piecewise (g := fun _ => f 0) continuousOn_const hm
    have he : f ⁻¹' s ∩ k = (k.piecewise f (fun _ => f 0)) ⁻¹' s ∩ k := by
      ext x
      by_cases hx : x ∈ k <;> simp [hx]
    rw [he]
    exact (hu hs).inter hm
  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hm) hs,
    Measure.restrict_apply' hm, Measure.restrict_apply hs,
    ← sf_area_image hk hinj hf hi ht inter_subset_right, image_preimage_inter]

/-- Every compact regular patch has finite area. -/
theorem sf_image_lt_top (hk : IsCompact k) (hinj : InjOn f k)
    (hf : ∀ a ∈ k, ContMDiffAt I₂ I₃ 1 f a)
    (hi : ∀ a ∈ k, Function.Injective (mfderiv I₂ I₃ f a)) :
    surfaceMeasure N (f '' k) < ⊤ := by
  have hh : (μH[2] : Measure Plane).IsAddHaarMeasure := by
    simpa using (isAddHaarMeasure_hausdorffMeasure (E := Plane))
  have hs : (surfaceMeasure Plane).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _ (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      ENNReal.ofReal_ne_top
  have hc : ContinuousOn (sfJac f) k :=
    fun x hx => (continuousAt_sfJac (hf x hx)).continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  rw [sf_area_image hk hinj hf hi hk.measurableSet Subset.rfl,sfParamArea,
    withDensity_apply _ hk.measurableSet]
  apply lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => ENNReal.ofReal C)
    hk.measurableSet ?_)
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top
  · intro y hy
    exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC y hy))

end RemovableSingularityLean.LocalGeometry
