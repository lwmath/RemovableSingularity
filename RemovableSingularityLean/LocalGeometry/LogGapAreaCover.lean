/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapAreaCompare
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Assembling local area estimates

Cut a finite open cover into disjoint Borel pieces. The same distortion
factor survives the sum, so taking it to one gives equality for arbitrary
Borel subsets of the compact patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {f : Plane → Space} {k : Set Plane}

private theorem area_sum {u v : Set Plane} {c : ℝ≥0∞}
    (hi : InjOn f k) (hc : ContinuousOn f k)
    (hu : u ⊆ k) (hv : v ⊆ k) (hd : Disjoint u v) (hm : MeasurableSet v)
    (h₁ : surfaceMeasure Space (f '' u) ≤ c * gapParamArea f u ∧
      gapParamArea f u ≤ c * surfaceMeasure Space (f '' u))
    (h₂ : surfaceMeasure Space (f '' v) ≤ c * gapParamArea f v ∧
      gapParamArea f v ≤ c * surfaceMeasure Space (f '' v)) :
    surfaceMeasure Space (f '' (u ∪ v)) ≤ c * gapParamArea f (u ∪ v) ∧
      gapParamArea f (u ∪ v) ≤ c * surfaceMeasure Space (f '' (u ∪ v)) := by
  have hd' : Disjoint (f '' u) (f '' v) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact Set.disjoint_left.mp hd hx ((hi (hv hy) (hu hx) he) ▸ hy)
  have hm' := hm.image_of_continuousOn_injOn (hc.mono hv) (hi.mono hv)
  rw [image_union, measure_union hd' hm', measure_union hd hm, mul_add, mul_add]
  exact ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

private theorem area_cover {c : ℝ≥0∞}
    (hk : IsCompact k) (hi : InjOn f k) (hc : ContinuousOn f k)
    (hloc : ∀ x ∈ k, ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧
      ∀ s : Set Plane, MeasurableSet s → s ⊆ k → s ⊆ U →
        surfaceMeasure Space (f '' s) ≤ c * gapParamArea f s ∧
        gapParamArea f s ≤ c * surfaceMeasure Space (f '' s))
    {s : Set Plane} (hs : MeasurableSet s) (hsk : s ⊆ k) :
    surfaceMeasure Space (f '' s) ≤ c * gapParamArea f s ∧
    gapParamArea f s ≤ c * surfaceMeasure Space (f '' s) := by
  classical
  choose U ho hx hu using (fun x : k => hloc x x.2)
  obtain ⟨I, hI⟩ := hk.elim_finite_subcover U ho
    (fun x hx' => mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩)
  have hcov := hsk.trans hI
  clear hI
  induction I using Finset.induction_on generalizing s with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, subset_empty_iff] at hcov
    simp [hcov]
  | @insert i I _ ih =>
    have hsub : s \ U i ⊆ ⋃ j ∈ I, U j := by
      intro x hx'
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hx'.1)
      obtain ⟨hj', hxj⟩ := mem_iUnion.mp hj
      rcases Finset.mem_insert.mp hj' with rfl | hj''
      · exact (hx'.2 hxj).elim
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj'', hxj⟩⟩
    have hu' : s ∩ U i ⊆ k := inter_subset_left.trans hsk
    have hv' : s \ U i ⊆ k := sdiff_subset.trans hsk
    have hd : Disjoint (s ∩ U i) (s \ U i) := disjoint_sdiff_right.mono_left inter_subset_right
    have he := area_sum hi hc hu' hv' hd (hs.diff (ho i).measurableSet)
      (hu i _ (hs.inter (ho i).measurableSet) hu' inter_subset_right)
      (ih (hs.diff (ho i).measurableSet) hv' hsub)
    rwa [inter_union_sdiff] at he

private theorem area_remove_factor {a b : ℝ≥0∞}
    (h : ∀ K : ℝ, 1 < K → a ≤ ENNReal.ofReal K ^ 3 * b) : a ≤ b := by
  have ht : Tendsto (fun K : ℝ => ENNReal.ofReal K ^ 3) (𝓝[>] 1) (𝓝 1) := by
    have h' := ENNReal.tendsto_ofReal
      (show Tendsto (fun K : ℝ => K) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds)
    simpa using ENNReal.Tendsto.pow (n := 3) h'
  have hl := ENNReal.Tendsto.mul_const (b := b) ht (Or.inl one_ne_zero)
  rw [one_mul] at hl
  exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun K hK => h K hK)

/-- A local two-sided multiplicative comparison at every scale yields
the exact surface area on every measurable part of a compact patch. -/
theorem gap_area_of_local_comparison
    (hk : IsCompact k) (hi : InjOn f k) (hc : ContinuousOn f k)
    (hloc : ∀ K : ℝ, 1 < K → ∀ x ∈ k, ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧
      ∀ s : Set Plane, MeasurableSet s → s ⊆ k → s ⊆ U →
        surfaceMeasure Space (f '' s) ≤ ENNReal.ofReal K ^ 3 * gapParamArea f s ∧
        gapParamArea f s ≤ ENNReal.ofReal K ^ 3 * surfaceMeasure Space (f '' s))
    {s : Set Plane} (hs : MeasurableSet s) (hsk : s ⊆ k) :
    surfaceMeasure Space (f '' s) = gapParamArea f s := by
  have hh (K : ℝ) (hK : 1 < K) := area_cover hk hi hc (hloc K hK) hs hsk
  exact le_antisymm (area_remove_factor (fun K hK => (hh K hK).1))
    (area_remove_factor (fun K hK => (hh K hK).2))

end RemovableSingularityLean.LocalGeometry
