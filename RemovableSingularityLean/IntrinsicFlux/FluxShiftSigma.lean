/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenSum
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Tactic.NormNum

/-!
# Tonelli on the exterior surface

§5. Compact surface pieces have finite area. Exhaust
the relatively closed surface inside the open set before restricting
to the exterior. No total area bound is needed.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_shift_sigma {S U P : Set E3} (hs : embedded_surface S)
    (hp : proper_in S U) (ho : IsOpen U) (d k : ℝ) :
    SigmaFinite ((surfaceMeasure E3).restrict (fluxOmega S P d k)) := by
  let μ := surfaceMeasure E3
  have he : closure S ∩ U = S :=
    Subset.antisymm hp.2 (fun _ hx => ⟨subset_closure hx,hp.1 hx⟩)
  have hc : IsLocallyClosed S := he ▸
    (isClosed_closure (s := S)).isLocallyClosed.inter ho.isLocallyClosed
  have : LocallyCompactSpace S := hc.locallyCompactSpace
  obtain ⟨K,hK,hU⟩ := (isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance : SigmaCompactSpace S))
  suffices hfin : SigmaFinite (μ.restrict S) from
    Measure.sigmaFinite_of_le (μ.restrict S) (Measure.restrict_mono (show fluxOmega S P d k ⊆ S from fun _ h => h.1) le_rfl)
  refine Measure.sigmaFinite_of_countable ((countable_range K).insert Sᶜ) ?_ ?_
  · rintro A (rfl | ⟨n,rfl⟩)
    · rw [Measure.restrict_apply (measurableSet_gap_surface hs).compl,compl_inter_self,measure_empty]
      exact ENNReal.zero_lt_top
    have hsub : K n ⊆ S := (iUnion_subset_iff.mp hU.subset) n
    refine (Measure.restrict_le_self (K n)).trans_lt (finite_area_of_compact_c1 ?_ (hK n) hsub)
    intro x hx
    obtain ⟨g,hg⟩ := hs x hx
    exact ⟨g,hg.1.of_le (by norm_num),hg.2⟩
  rw [sUnion_insert,sUnion_range,hU,compl_union_self]

end RemovableSingularityLean.IntrinsicFlux
