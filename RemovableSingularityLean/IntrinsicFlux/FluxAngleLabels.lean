/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAnglePair
import Mathlib.Topology.Bases

/-!
# Countably many angle labels for a selected fan

§5. Cover the graph of the last minimizing
time in the polar parameter plane. This needs no continuity of that
time. Each chosen angle label is continuous on an open set in space.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

theorem flux_angle_labels {S : Set E3} {s : E3 → ℝ} {A : Q → E3 × E3} {T : ℝ → ℝ}
    {G : ℝ → E3 → Q}
    (hc : ∀ θ ∈ Ioc (-π) π, FluxAngleChart S s A (T θ,θ) (G θ))
    (hX : ∀ θ ∈ Ioc (-π) π, ContinuousAt (fun z => (A z).1) (T θ,θ)) :
    ∃ (L : Set ℝ) (U : ℝ → Set E3), L.Countable ∧
      (∀ φ ∈ L, IsOpen (U φ) ∧ ContinuousOn (fun x => (G φ x).2) (U φ)) ∧
      ∀ θ ∈ Ioc (-π) π, ∃ φ ∈ L, (A (T θ,θ)).1 ∈ U φ ∧ (G φ (A (T θ,θ)).1).2 = θ := by
  let X := fun z => (A z).1
  let D := (fun θ => (T θ,θ)) '' Ioc (-π) π
  let U := fun φ => interior {x | ContinuousAt (G φ) x}
  let W := fun q : Q => {z | G q.2 (X z) = z ∧ X z ∈ U q.2}
  have hw : ∀ q ∈ D, W q ∈ 𝓝[D] q := by
    rintro _ ⟨θ,hθ,rfl⟩
    obtain ⟨_,hg,hi,_⟩ := hc θ hθ
    have hu : U θ ∈ 𝓝 (X (T θ,θ)) := by
      apply isOpen_interior.mem_nhds
      exact mem_interior_iff_mem_nhds.mpr ((hg.eventually (by simp)).mono fun _ h => h.continuousAt)
    exact mem_nhdsWithin_of_mem_nhds (hi.and ((hX θ hθ) hu))
  obtain ⟨B,_,hB,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hw
  refine ⟨Prod.snd '' B,U,hB.image _,fun φ _ => ⟨isOpen_interior,?_⟩,?_⟩
  · intro x hx
    have h : ContinuousAt (G φ) x := interior_subset hx
    exact h.snd.continuousWithinAt
  intro θ hθ
  obtain ⟨q,hq,hW⟩ := mem_iUnion₂.mp (hcov (show (T θ,θ) ∈ D from ⟨θ,hθ,rfl⟩))
  exact ⟨q.2,⟨q,hq,rfl⟩,hW.2,congrArg Prod.snd hW.1⟩

end RemovableSingularityLean.IntrinsicFlux
