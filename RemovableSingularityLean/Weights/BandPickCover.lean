/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPick
import Mathlib.Tactic.Linarith

/-!
# Recovering every hit without multiplicity

§6. Each height of a finite segment is the first hit above
some rational threshold. The image of a sufficiently large finite
set of thresholds recovers all hits after discarding the sentinel.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

theorem band_pick_cover {S : Set E3} {T : ℝ} {p : E3 × E3}
    (hf : (bandAtoms (closure S) p.1 p.2 T).Finite) :
    ∀ᶠ Q : Finset ℚ in atTop,
      ((Q.image fun q : ℚ => bandPick S T q p).filter (· ≤ T)) =
        bandSupport (closure S) p.1 p.2 T := by
  let A := bandAtoms (closure S) p.1 p.2 T
  let F := bandSupport (closure S) p.1 p.2 T
  have he (t : ℝ) (ht : t ∈ F) : ∃ q : ℚ, bandPick S T q p = t := by
    have ht' := (mem_band_support hf t).mp ht
    have hlo : ∃ q : ℚ, (q : ℝ) ≤ t ∧ ∀ u ∈ A, (q : ℝ) ≤ u → t ≤ u := by
      by_cases h : (A ∩ Iio t).Nonempty
      · let v := sSup (A ∩ Iio t)
        have hg : IsGreatest (A ∩ Iio t) v := (hf.inter_of_left (Iio t)).isCompact.isGreatest_sSup h
        obtain ⟨hv,hv'⟩ := hg
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show v < t from hv.2)
        exact ⟨q,hq'.le,fun u hu hu' => le_of_not_gt fun h' =>
          hq.not_ge (hu'.trans (hv' ⟨hu,h'⟩))⟩
      obtain ⟨q,hq⟩ := exists_rat_lt t
      exact ⟨q,hq.le,fun u hu _ => le_of_not_gt fun h' => h ⟨u,hu,h'⟩⟩
    obtain ⟨q,hq,hq'⟩ := hlo
    have hl := band_pick_least S T q p
    refine ⟨q,le_antisymm (hl.2 (mem_insert_of_mem _ ⟨ht',hq⟩)) ?_⟩
    rcases hl.1 with h|h
    · rw [h]
      exact ((abs_le.mp ht'.1).2).trans (le_add_of_nonneg_right zero_le_one)
    exact hq' _ h.1 h.2
  have hall : ∀ᶠ Q : Finset ℚ in atTop, ∀ t ∈ F, ∃ q ∈ Q, bandPick S T q p = t := by
    refine (Finset.eventually_all _).mpr ?_
    intro t ht
    obtain ⟨q,hq⟩ := he t ht
    filter_upwards [eventually_ge_atTop ({q} : Finset ℚ)] with Q hQ
    exact ⟨q,hQ (Finset.mem_singleton_self _),hq⟩
  filter_upwards [hall] with Q hQ
  ext t
  rw [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨q,_,rfl⟩,ht⟩
    rcases (band_pick_least S T q p).1 with h|h
    · linarith only [ht,h]
    exact (mem_band_support hf _).mpr h.1
  intro ht
  exact ⟨hQ t ht,(abs_le.mp ((mem_band_support hf t).mp ht).1).2⟩

end RemovableSingularityLean.Weights
