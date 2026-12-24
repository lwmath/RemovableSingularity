/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMass
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Measurable signed heights from closed normal segments

§6. Take the first intersection at or above a given
height, with value T + 1 if there is none. For measurable dependence
on the center and direction use the closure of the surface. Properness
later identifies its hits with the original ones in the punctured ball.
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

@[expose] noncomputable def bandPick (S : Set E3) (T q : ℝ) (p : E3 × E3) : ℝ :=
  sInf (insert (T+1) (bandAtoms (closure S) p.1 p.2 T ∩ Ici q))

theorem band_pick_least (S : Set E3) (T q : ℝ) (p : E3 × E3) :
    IsLeast (insert (T+1) (bandAtoms (closure S) p.1 p.2 T ∩ Ici q)) (bandPick S T q p) := by
  have he : bandAtoms (closure S) p.1 p.2 T =
      Icc (-T) T ∩ bandPoint p.1 p.2 ⁻¹' closure S := by
    ext t
    exact and_congr abs_le Iff.rfl
  apply IsCompact.isLeast_sInf _ (insert_nonempty _ _)
  rw [he]
  exact ((isCompact_Icc.inter_right
    (isClosed_closure.preimage (band_point_continuous _ _))).inter_right isClosed_Ici).insert _

theorem band_pick_measurable (S : Set E3) (T q : ℝ) : Measurable (bandPick S T q) := by
  refine measurable_of_Iic fun a => ?_
  by_cases ha : T+1 ≤ a
  · have he : bandPick S T q ⁻¹' Iic a = univ := eq_univ_of_forall fun p =>
      ((band_pick_least S T q p).2 (mem_insert _ _)).trans ha
    rw [he]
    exact MeasurableSet.univ
  let Y := Icc (-T) T
  have : CompactSpace Y := isCompact_iff_compactSpace.mp isCompact_Icc
  let f := fun z : (E3 × E3) × Y => bandPoint z.1.1 z.1.2 z.2
  have hc : Continuous f := by unfold f bandPoint; fun_prop
  let R := f ⁻¹' closure S ∩ (fun z : (E3 × E3) × Y => (z.2 : ℝ)) ⁻¹' Icc q a
  have hr : IsClosed R := (isClosed_closure.preimage hc).inter
    (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd))
  have he : bandPick S T q ⁻¹' Iic a = Prod.fst '' R := by
    ext p
    have hl := band_pick_least S T q p
    constructor
    · intro hp
      change bandPick S T q p ≤ a at hp
      rcases hl.1 with h|h
      · exact (ha (h ▸ hp)).elim
      exact ⟨(p,⟨_,abs_le.mp h.1.1⟩),⟨h.1.2,h.2,hp⟩,rfl⟩
    · rintro ⟨⟨p,t⟩,ht,rfl⟩
      exact (hl.2 (mem_insert_of_mem _ ⟨⟨abs_le.mpr t.property,ht.1⟩,ht.2.1⟩)).trans ht.2.2
  rw [he]
  exact (isClosedMap_fst_of_compactSpace R hr).measurableSet

end RemovableSingularityLean.Weights
