/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Topology.Order.IntermediateValue

/-!
# Intrinsic separation during simultaneous turns

§5. The distance between two moving points is
continuous in the extended half-line. This also applies when
different components of the surface are present.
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
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_turn_separation {S : Set E3} {γ η : ℝ → E3} {I : Set ℝ}
    (hs : embedded_surface S) (hg : ContinuousOn γ I) (hh : ContinuousOn η I)
    (hγ : MapsTo γ I S) (hη : MapsTo η I S) :
    ContinuousOn (fun u => D S (γ u) (η u)) I := by
  intro u hu
  refine ENNReal.tendsto_nhds_of_Icc fun ε hε => ?_
  have h₁ := (mass_distance_continuous hs (γ u)).comp hg hγ u hu
  have h₂ := (mass_distance_continuous hs (η u)).comp hh hη u hu
  have ht : 0 < ε/2 := ENNReal.div_pos hε.ne' (by norm_num)
  have he (z) (hz : z ∈ S) : D S z z < ε/2 := by rw [intrinsicEDist_self hz]; exact ht
  filter_upwards [h₁.eventually (gt_mem_nhds (he _ (hγ hu))),
    h₂.eventually (gt_mem_nhds (he _ (hη hu)))] with v hv hw
  change D S (γ u) (γ v) < ε/2 at hv
  change D S (η u) (η v) < ε/2 at hw
  have hsum : D S (γ u) (γ v) + D S (η u) (η v) ≤ ε :=
    (add_le_add hv.le hw.le).trans_eq (ENNReal.add_halves _)
  have htri (a b c d : E3) : D S a b ≤ D S c d + (D S a c + D S b d) := by
    refine (intrinsicEDist_triangle S a c b).trans
      ((add_le_add_right (intrinsicEDist_triangle S c d b) _).trans_eq ?_)
    rw [intrinsicEDist_comm S d b]
    ac_rfl
  refine ⟨tsub_le_iff_right.mpr ((htri _ _ _ _).trans (add_le_add_right hsum _)),?_⟩
  rw [intrinsicEDist_comm S (γ u) (γ v),intrinsicEDist_comm S (η u) (η v)] at hsum
  exact (htri _ _ _ _).trans (add_le_add_right hsum _)

end RemovableSingularityLean.IntrinsicFlux
