/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The curvature weight in the averaged turn

§5. Use the radius with scale one quarter at its own
center. Restrict the weight to the interior of the working region,
without a measurability assumption on that region.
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

/-- The factor 1 + |A| where we use the normal variation. -/
@[expose] noncomputable def fluxTurnCurvature (S V : Set E3) : E3 → ℝ≥0∞ :=
  (S ∩ interior V).indicator (fun x => E (1 + gapBaseCurvature S x))

theorem flux_turn_curvature {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T) :
    let s := fluxRadius S P d k
    Measurable (fluxTurnCurvature S V) ∧
    (∀ x ∈ S ∩ V, 0 < s x ∧ s x * (1 + gapBaseCurvature S x) ≤ 8) ∧
    ∀ x ∈ S, fluxTurnCurvature S V x ≤ E 8 / E (s x) := by
  classical
  intro s
  have hm : Measurable (fluxTurnCurvature S V) := by
    let W := S ∩ interior V
    have hc : ContinuousOn (fun x => 1 + gapBaseCurvature S x) W :=
      continuousOn_const.add ((continuousOn_gapBaseCurvature hs).mono inter_subset_left)
    have hW : MeasurableSet W := (measurableSet_gap_surface hs).inter isOpen_interior.measurableSet
    have he := (hc.measurable_piecewise (g := fun _ => 0) continuousOn_const hW).ennreal_ofReal
    convert he using 1
    ext x
    by_cases hx : x ∈ W
    · rw [fluxTurnCurvature,indicator_of_mem hx,piecewise_eq_of_mem _ _ _ hx]
    rw [fluxTurnCurvature,indicator_of_notMem hx,piecewise_eq_of_notMem _ _ _ hx,ENNReal.ofReal_zero]
  obtain ⟨_,_,_,_,_,_,_,_,_,hscale,_⟩ := hsel
  have hb (x) (hx : x ∈ S ∩ V) : 0 < s x ∧ s x * (1 + gapBaseCurvature S x) ≤ 8 := by
    obtain ⟨hp,hu,_,_,_,hk',_⟩ := (hscale (1/4) (by constructor <;> norm_num)).2 x hx
    have h := hk' x hx.1 ((intrinsicEDist_self hx.1).trans_le bot_le)
    change 0 < 1/4*s x at hp
    change 1/4*s x ≤ 1 at hu
    change 1/4*s x * gapBaseCurvature S x ≤ 1 at h
    constructor <;> linarith only [hp,hu,h]
  refine ⟨hm,hb,?_⟩
  intro x hx
  by_cases hv : x ∈ interior V
  · obtain ⟨hpos,hb'⟩ := hb x ⟨hx,interior_subset hv⟩
    rw [fluxTurnCurvature,indicator_of_mem (show x ∈ S ∩ interior V from ⟨hx,hv⟩),
      ← ENNReal.ofReal_div_of_pos hpos]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hpos).mpr (by rwa [mul_comm]))
  simp [fluxTurnCurvature,hv]

end RemovableSingularityLean.IntrinsicFlux
