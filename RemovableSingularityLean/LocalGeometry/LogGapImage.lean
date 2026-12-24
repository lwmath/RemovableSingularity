/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapArea
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Integrals on the image of an open surface patch

§2. Exhaust the open parameter set by
compact sets to transport the normalized area measure. The restriction
of the chart to its domain is a measurable embedding. This allows both
integrability and integral identities for arbitrary scalar functions on
the ambient space, including functions specified only on the patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {X : Plane → Space} {s : Set Plane}
  (hs : IsOpen s) (hinj : InjOn X s) (hX : ContDiffOn ℝ 2 X s)
  (hi : ∀ x ∈ s, Function.Injective (fderiv ℝ X x))

include hs hinj hX hi

/-- The area formula holds on the full open patch, including when its
area is infinite. -/
theorem gap_map_paramArea_open :
    Measure.map X ((gapParamArea X).restrict s) =
      (surfaceMeasure Space).restrict (X '' s) := by
  let : LocallyCompactSpace s := hs.locallyCompactSpace
  let K := fun n => ((↑) : s → Plane) '' compactCovering s n
  have hk (n) : IsCompact (K n) := (isCompact_compactCovering s n).image continuous_subtype_val
  have hm : Monotone K := fun _ _ h => image_mono (compactCovering_subset s h)
  have hc : ⋃ n, K n = s := by
    unfold K
    rw [← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
  have hsub (n) : K n ⊆ s := Subtype.coe_image_subset s _
  ext U hU
  have hm₁ : Monotone fun n => X ⁻¹' U ∩ K n := fun _ _ h => inter_subset_inter_right _ (hm h)
  have hm₂ : Monotone fun n => U ∩ X '' K n := fun _ _ h =>
    inter_subset_inter_right _ (image_mono (hm h))
  rw [Measure.map_apply_of_aemeasurable (hX.continuousOn.aemeasurable hs.measurableSet) hU,
    Measure.restrict_apply' hs.measurableSet, Measure.restrict_apply hU,
    ← hc, image_iUnion, inter_iUnion, inter_iUnion, hm₁.measure_iUnion, hm₂.measure_iUnion]
  refine iSup_congr fun n => ?_
  have hKn := (hk n).measurableSet
  have hXn := hX.continuousOn.mono (hsub n)
  have hreg (x) (hx : x ∈ K n) : ContDiffAt ℝ 1 X x :=
    (hX.contDiffAt (hs.mem_nhds (hsub n hx))).of_le (by norm_num)
  rw [← Measure.restrict_apply' hKn,
    ← Measure.map_apply_of_aemeasurable (hXn.aemeasurable hKn) hU,
    gap_map_paramArea (hk n) (hinj.mono (hsub n)) hreg (fun x hx => hi x (hsub n hx)),
    Measure.restrict_apply hU]

private theorem gap_map_paramArea_subtype :
    Measure.map (s.domRestrict X) (Measure.comap ((↑) : s → Plane) (gapParamArea X)) =
      (surfaceMeasure Space).restrict (X '' s) := by
  rw [← gap_map_paramArea_open hs hinj hX hi, ← map_comap_subtype_coe hs.measurableSet,
    AEMeasurable.map_map_of_aemeasurable _ measurable_subtype_coe.aemeasurable]
  · rfl
  · rw [map_comap_subtype_coe hs.measurableSet]
    exact hX.continuousOn.aemeasurable hs.measurableSet

/-- Almost-everywhere properties transfer in both directions. No measurability
of the predicate is needed. -/
theorem ae_gap_image_iff (p : Space → Prop) :
    (∀ᵐ y ∂(surfaceMeasure Space).restrict (X '' s), p y) ↔
      ∀ᵐ x ∂(gapParamArea X).restrict s, p (X x) := by
  have he := hX.continuousOn.measurableEmbedding hs.measurableSet hinj
  rw [← gap_map_paramArea_subtype hs hinj hX hi, he.ae_map_iff,
    ae_restrict_iff_subtype hs.measurableSet]
  rfl

/-- Integrability on an open patch is equivalent to integrability in coordinates. -/
theorem integrableOn_gap_image_iff (g : Space → ℝ) :
    IntegrableOn g (X '' s) (surfaceMeasure Space) ↔
      IntegrableOn (g ∘ X) s (gapParamArea X) := by
  have he := hX.continuousOn.measurableEmbedding hs.measurableSet hinj
  rw [integrableOn_iff_comap_subtypeVal hs.measurableSet, IntegrableOn,
    ← gap_map_paramArea_subtype hs hinj hX hi, he.integrable_map_iff]
  rfl

/-- Integral of an arbitrary scalar function on the chart image. -/
theorem integral_gap_image (g : Space → ℝ) :
    (∫ y in X '' s, g y ∂surfaceMeasure Space) = ∫ x in s, g (X x) ∂gapParamArea X := by
  have he := hX.continuousOn.measurableEmbedding hs.measurableSet hinj
  rw [← gap_map_paramArea_subtype hs hinj hX hi, he.integral_map]
  exact integral_subtype_comap hs.measurableSet (fun x => g (X x))

end RemovableSingularityLean.LocalGeometry
