/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassPartition
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Summing the curvature tail estimate over the nearest-center cells

§4. Choose the cells before the weights. The covered set
contains the small-radius tail, and disjointness permits summing both
integrals on exactly the same union without a multiplicity factor.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal

variable {S U V : Set E3} {d : ℝ}

local notation "δ" => intrinsicEDist S
local notation "κ" => gapBaseCurvature S

/-- One compact window works for all sufficiently small scales. Each partition transfers
any common integral bound on its cells to the tail with the same constant. -/
theorem mass_sum_eventually (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hk : IsCompact (closure (S ∩ V))) (hu : closure (S ∩ V) ⊆ U)
    (hd : 0 < d) :
    ∃ K : Set E3, IsCompact K ∧ K ⊆ U ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ (C : Set E3) (rank : E3 → ℕ), let D := massCell S C rank t
        C.Finite ∧ C ⊆ S ∩ K ∧ (C.Pairwise fun x y => ENNReal.ofReal t ≤ δ x y) ∧
        C.PairwiseDisjoint D ∧
        {x ∈ S ∩ V | cappedRadius S d x < t} ⊆ ⋃ z ∈ C, D z ∧
        (⋃ z ∈ C, D z) = {x ∈ S | ∃ z ∈ C, δ x z < ENNReal.ofReal (2 * t)} ∧
        (∀ z ∈ C, MeasurableSet (D z) ∧ D z ⊆ S ∩ K ∧ 1 / (2 * t) < κ z ∧
          ∀ y ∈ S, δ z y ≤ ENNReal.ofReal (1 / (8 * κ z)) →
            y ∈ D z ∧ κ y ≤ 2 * κ z) ∧
        ∀ (μ : Measure E3) (W G : E3 → ℝ≥0∞) (A : ℝ≥0∞),
          (∀ z ∈ C, (∫⁻ x in D z, W x ∂μ) ≤ A * ∫⁻ x in D z, G x ∂μ) →
          (∫⁻ x in {x ∈ S ∩ V | cappedRadius S d x < t}, W x ∂μ) ≤
            A * ∫⁻ x in S ∩ U, G x ∂μ := by
  obtain ⟨K, hK, hKU, hpart⟩ := mass_partition_eventually hs hp ho hk hu hd
  refine ⟨K, hK, hKU, ?_⟩
  filter_upwards [hpart] with t ht
  obtain ⟨C, rank, hc, hck, hsep, hdis, hcov, heq, hcell⟩ := ht
  refine ⟨C, rank, hc, hck, hsep, hdis, hcov, heq, hcell, ?_⟩
  intro μ W G A hbound
  let D := massCell S C rank t
  have hm (z) (hz : z ∈ C) : MeasurableSet (D z) := (hcell z hz).1
  have hsub : (⋃ z ∈ C, D z) ⊆ S ∩ U := by
    intro x hx
    obtain ⟨z, hz, hx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨hxs, hxk⟩ := (hcell z hz).2.1 hx'
    exact ⟨hxs, hKU hxk⟩
  calc
    _ ≤ ∫⁻ x in ⋃ z ∈ C, D z, W x ∂μ := lintegral_mono_set hcov
    _ ≤ A * ∫⁻ x in ⋃ z ∈ C, D z, G x ∂μ := by
      rw [lintegral_biUnion hc.countable hm hdis, lintegral_biUnion hc.countable hm hdis,
        ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun z => hbound z z.property
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set hsub) A

end RemovableSingularityLean.OneSidedCurvature
