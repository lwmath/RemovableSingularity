/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcTransfer
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Interface jump determined by the two arrivals

§5. At a double point the diameter of the
incoming velocities is exactly the jump in either ordering. This
description depends only on the point, independently of chart labels.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

/-- A scalar times the jump times the arc speed. -/
@[expose] noncomputable def fluxWeightedDensity (S : Set E3) (s w : E3 → ℝ)
    (γ : ℝ → E3) (t : ℝ) : ℝ≥0∞ :=
  E (w (γ t) * (Metric.diam (fluxIncoming S s (γ t)) * ‖deriv γ t‖))

/-- The density of the weighted interface trace with respect to the arc parameter. -/
@[expose] noncomputable def fluxArcDensity (S : Set E3) (s f : E3 → ℝ)
    (γ : ℝ → E3) (t : ℝ) : ℝ≥0∞ :=
  E (f (γ t) ^ 2 * s (γ t) * gapBaseCurvature S (γ t) ^ 2 *
    (Metric.diam (fluxIncoming S s (γ t)) * ‖deriv γ t‖))

theorem flux_double_jump {S : Set E3} {s : E3 → ℝ} {Y : E3 × ℝ → E3 × E3}
    {J : Set (E3 × ℝ)} {x : E3} {q r : E3 × ℝ}
    (hb : BijOn (fun a => (Y a).2) {a ∈ J | (Y a).1 = x} (fluxIncoming S s x))
    (hf : ∃ a b, a ≠ b ∧ {u ∈ J | (Y u).1 = x} = {a,b})
    (hq : q ∈ J) (hr : r ∈ J) (hne : q ≠ r) (he : (Y q).1 = x) (he' : (Y r).1 = x) :
    {u ∈ J | (Y u).1 = x} = {q,r} ∧
      Metric.diam (fluxIncoming S s x) = ‖(Y q).2 - (Y r).2‖ := by
  obtain ⟨a,b,_,hab⟩ := hf
  have hq' : q ∈ ({a,b} : Set _) := hab ▸ (show q ∈ {u ∈ J | (Y u).1 = x} from ⟨hq,he⟩)
  have hr' : r ∈ ({a,b} : Set _) := hab ▸ (show r ∈ {u ∈ J | (Y u).1 = x} from ⟨hr,he'⟩)
  have hp : {u ∈ J | (Y u).1 = x} = {q,r} := by
    rw [hab]
    simp only [mem_insert_iff,mem_singleton_iff] at hq' hr'
    rcases hq' with rfl | rfl <;> rcases hr' with rfl | rfl
    · contradiction
    · rfl
    · exact pair_comm _ _
    · contradiction
  refine ⟨hp,?_⟩
  rw [← hb.image_eq,hp,image_pair,Metric.diam_pair,dist_eq_norm]

end RemovableSingularityLean.IntrinsicFlux
