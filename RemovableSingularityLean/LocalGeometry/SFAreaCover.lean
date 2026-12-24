/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFAreaJacobian
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Patching local distortion bounds

§2. A comparison on arbitrary Borel subsets of a neighborhood
extends by disjoint cutting, without counting overlaps twice.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Metric Filter Bundle
open scoped Topology ENNReal Bundle ContDiff Manifold RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N]
  [MeasurableSpace N] [BorelSpace N]
  {f : Plane → N} {k : Set Plane} {a : Plane}

/-- Local exactness by compact induction, with the same multiplicative
distortion on all pieces of a Borel cut. -/
theorem sf_area_cover {μ : Measure Plane} {c : ℝ≥0∞}
    (hk : IsCompact k) (hi : InjOn f k) (hc : ContinuousOn f k)
    (hloc : ∀ x ∈ k, ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧
      ∀ s : Set Plane, MeasurableSet s → s ⊆ k → s ⊆ U →
        surfaceMeasure N (f '' s) ≤ c * μ s ∧ μ s ≤ c * surfaceMeasure N (f '' s))
    {s : Set Plane} (hs : MeasurableSet s) (hsk : s ⊆ k) :
    surfaceMeasure N (f '' s) ≤ c * μ s ∧ μ s ≤ c * surfaceMeasure N (f '' s) := by
  let P (A : Set Plane) := ∃ U : Set Plane, IsOpen U ∧ A ⊆ U ∧
    ∀ t : Set Plane, MeasurableSet t → t ⊆ k → t ⊆ U →
      surfaceMeasure N (f '' t) ≤ c * μ t ∧ μ t ≤ c * surfaceMeasure N (f '' t)
  have hP : P k := by
    refine hk.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨∅,isOpen_empty,Subset.rfl,fun t _ _ ht => ?_⟩
      simp [subset_empty_iff.mp ht]
    · rintro a b hab ⟨U,hu,hb,h⟩
      exact ⟨U,hu,hab.trans hb,h⟩
    · rintro a b ⟨U,hu,ha,h₁⟩ ⟨V,hv,hb,h₂⟩
      refine ⟨U ∪ V,hu.union hv,union_subset_union ha hb,fun t ht htk ht' => ?_⟩
      have ha' : t ∩ U ⊆ k := inter_subset_left.trans htk
      have hb' : t \ U ⊆ k := sdiff_subset.trans htk
      have hbV : t \ U ⊆ V := fun x hx => (ht' hx.1).resolve_left hx.2
      have hd : Disjoint (t ∩ U) (t \ U) := disjoint_sdiff_right.mono_left inter_subset_right
      have hd' : Disjoint (f '' (t ∩ U)) (f '' (t \ U)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
        exact Set.disjoint_left.mp hd hx ((hi (hb' hy) (ha' hx) he) ▸ hy)
      have hm := ht.diff hu.measurableSet
      have hm' := hm.image_of_continuousOn_injOn (hc.mono hb') (hi.mono hb')
      have hA := h₁ _ (ht.inter hu.measurableSet) ha' inter_subset_right
      have hB := h₂ _ hm hb' hbV
      have hL := add_le_add hA.1 hB.1
      have hR := add_le_add hA.2 hB.2
      rw [← mul_add,← measure_union hd hm,← measure_union hd' hm',← image_union,
        inter_union_sdiff] at hL hR
      exact ⟨hL,hR⟩
    · intro x hx
      obtain ⟨U,hu,hxU,h⟩ := hloc x hx
      exact ⟨U,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxU),U,hu,Subset.rfl,h⟩
  obtain ⟨U,_,hsU,h⟩ := hP
  exact h s hs hsk (hsk.trans hsU)

end RemovableSingularityLean.LocalGeometry
