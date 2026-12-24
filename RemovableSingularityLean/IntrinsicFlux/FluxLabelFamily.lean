/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngleLabels
import RemovableSingularityLean.IntrinsicFlux.FluxLabelPiece
import Mathlib.Tactic.Choose

/-!
# Countable family of continuous labels on an arc

§5. Use countably many angle labels per center.
The measurable domain of a label keeps exactly the points whose terminal
state has the required position. Every center and angle over each point
is recovered, including the angle π.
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

theorem flux_label_family {S Z : Set E3} {s : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {G : E3 × ℝ → E3 → Q} {γ : ℝ → E3} {I : Set ℝ}
    (hZ : Z.Countable) (hI : MeasurableSet I) (hγ : ContinuousOn γ I)
    (hc : ∀ q ∈ Z ×ˢ Ioc (-π) π, FluxAngleChart S s (A q.1) (T q.1 q.2,q.2) (G q))
    (hX : ∀ p ∈ Z, ∀ θ ∈ Ioc (-π) π, ContinuousAt (fun z => (A p z).1) (T p θ,θ))
    (hY : ∀ p ∈ Z, Measurable ((Ioc (-π) π).domRestrict
      (fun θ => (fluxEndpoint A T (p,θ)).1))) :
    let Y := fluxEndpoint A T
    ∃ (C : Set (E3 × ℝ)) (D : E3 × ℝ → Set ℝ) (α : E3 × ℝ → ℝ → ℝ), C.Countable ∧
      C ⊆ Z ×ˢ (univ : Set ℝ) ∧
      (∀ i ∈ C, MeasurableSet (D i) ∧ ContinuousOn (α i) (D i) ∧
        ∀ t ∈ D i, t ∈ I ∧ (i.1,α i t) ∈ Z ×ˢ Ioc (-π) π ∧ (Y (i.1,α i t)).1 = γ t) ∧
      ∀ t ∈ I, ∀ q ∈ Z ×ˢ Ioc (-π) π, (Y q).1 = γ t →
        ∃ i ∈ C, t ∈ D i ∧ (i.1,α i t) = q := by
  intro Y
  choose! L U hL hU hcov using fun p (hp : p ∈ Z) =>
    flux_angle_labels (G := fun θ => G (p,θ)) (A := A p) (T := T p)
      (fun θ hθ => hc (p,θ) ⟨hp,hθ⟩) (hX p hp)
  let C := {i : E3 × ℝ | i.1 ∈ Z ∧ i.2 ∈ L i.1}
  have hC : C.Countable := by
    refine (hZ.biUnion (fun p hp => (hL p hp).image (fun θ => (p,θ)))).mono ?_
    rintro ⟨p,θ⟩ ⟨hp,hθ⟩
    exact mem_iUnion₂.mpr ⟨p,hp,θ,hθ,rfl⟩
  let α := fun i t => (G i (γ t)).2
  let D := fun i : E3 × ℝ => {t ∈ I | γ t ∈ U i.1 i.2 ∧ α i t ∈ Ioc (-π) π ∧
    (Y (i.1,α i t)).1 = γ t}
  refine ⟨C,D,α,hC,fun _ h => ⟨h.1,mem_univ _⟩,?_,?_⟩
  · intro i h
    obtain ⟨ho,hg⟩ := hU i.1 h.1 i.2 h.2
    obtain ⟨hm,hc⟩ := flux_label_piece hI hγ ho hg (hY i.1 h.1)
    exact ⟨hm,hc,fun _ ht => ⟨ht.1,⟨h.1,ht.2.2.1⟩,ht.2.2.2⟩⟩
  rintro t ht ⟨p,θ⟩ ⟨hp,hθ⟩ he
  obtain ⟨φ,hφ,hu,hg⟩ := hcov p hp θ hθ
  change (A p (T p θ,θ)).1 = γ t at he
  rw [he] at hu hg
  have he' : α (p,φ) t = θ := hg
  refine ⟨(p,φ),⟨hp,hφ⟩,⟨ht,hu,he'.symm ▸ hθ,?_⟩,Prod.ext rfl he'⟩
  change (Y (p,α (p,φ) t)).1 = γ t
  rw [he']
  exact he

end RemovableSingularityLean.IntrinsicFlux
