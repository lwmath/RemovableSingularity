/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabFar
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabWhole
import RemovableSingularityLean.OneSidedCurvature.TubeSlabCost
public import RemovableSingularityLean.OneSidedCurvature.TubeCutDistance
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-!
# Area outside the whole sections

§4. Split the remaining surface according to intrinsic
distance to the marked set. The capped distance gives measurability
even if the set of marks is not countable.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {G : Set E3} {P : E3 → Plane}

theorem tube_slab_remainder_scale :
    ∃ B : ℝ, 0 < B ∧ ∀ {S Z G : Set E3} {P : E3 → Plane} {p q₀ : Plane} {R t ρ : ℝ},
    embedded_surface S → MeasurableSet G → LipschitzWith 1 P →
    (∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z) →
    (∀ {D : Set Plane} {u : Plane → E3}, IsOpen D → ContinuousOn u D →
      (∀ y ∈ D, u y ∈ G ∧ P (u y) = y) →
      ∀ y ∈ D, ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2) →
    G ⊆ S → t ∈ Ioc (0 : ℝ) ρ → t ≤ R →
    let D := ball p R
    let A := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E t}
    let V := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E (6 * t)}
    D ⊆ ball q₀ ρ →
    (∀ q ∈ S, P q ∈ D → q ∉ A →
      ∃ g : Plane → E3, g (P q) = q ∧ ContinuousOn g (ball (P q) (t / 4)) ∧
        ∀ y ∈ ball (P q) (t / 4), g y ∈ G ∧ P (g y) = y) →
    μ ({x ∈ S | P x ∈ D} \ tubeSlabWhole G P D) ≤ E (B * ρ ^ 2 / t ^ 2) * μ V := by
  obtain ⟨c,hc,hfar⟩ := tube_slab_far
  obtain ⟨B,hB,hcost⟩ := tube_slab_cost_scale hc
  refine ⟨B,hB,?_⟩
  intro S Z G P p q₀ R t ρ hs hmg hp hloc hreg hgs ht hR D A V hd hchart
  let N := {x ∈ S | P x ∈ D} \ tubeSlabWhole G P D
  let M := N \ A
  have hmS := measurableSet_gap_surface hs
  have hmA : MeasurableSet A := by
    have hm : Measurable (fun y : S => tubeCutDistance S Z t y) :=
      (continuousOn_iff_continuous_domRestrict.mp
        (tube_cut_distance_continuous (Z := Z) (R := t) hs)).measurable
    have hi := (tube_cut_distance (S := S) (Z := Z) ht.1.le).2.2 le_rfl
    have he : A = ((↑) : S → E3) '' {y : S | tubeCutDistance S Z t y < t} := by
      ext y
      refine ⟨fun h => ⟨⟨y,h.1⟩,(hi y).mpr h.2,rfl⟩,?_⟩
      rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,(hi _).mp hw⟩
    rw [he]
    exact hmS.subtype_image (measurableSet_lt hm measurable_const)
  have hmN : MeasurableSet N :=
    (hmS.inter (hp.continuous.measurable isOpen_ball.measurableSet)).diff
      (tube_slab_whole_measurable hp.continuous isOpen_ball hloc hmg)
  have hsub : N ⊆ M ∪ V := by
    intro x hx
    by_cases ha : x ∈ A
    · obtain ⟨hs',z,hz,h⟩ := ha
      exact Or.inr ⟨hs',z,hz,h.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [ht.1]))⟩
    · exact Or.inl ⟨hx,ha⟩
  refine hcost hd ht ((measure_mono hsub).trans (measure_union_le M V)) ?_
  refine hfar hp hloc hreg hgs ht.1 hR hchart (hmN.diff hmA) ?_
  intro x hx
  exact ⟨hx.1.1.1,hx.2,hx.1.1.2,fun hg => hx.1.2 ⟨hx.1.1.2,hg⟩⟩


theorem tube_slab_remainder :
    ∃ B : ℝ, 0 < B ∧ ∀ {S Z G : Set E3} {P : E3 → Plane} {p : Plane} {R t : ℝ},
    embedded_surface S → MeasurableSet G → LipschitzWith 1 P →
    (∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z) →
    (∀ {D : Set Plane} {u : Plane → E3}, IsOpen D → ContinuousOn u D →
      (∀ y ∈ D, u y ∈ G ∧ P (u y) = y) →
      ∀ y ∈ D, ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2) →
    G ⊆ S → t ∈ Ioc (0 : ℝ) 1 → t ≤ R →
    let D := ball p R
    let A := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E t}
    let V := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E (6 * t)}
    D ⊆ ball 0 1 →
    (∀ q ∈ S, P q ∈ D → q ∉ A →
      ∃ g : Plane → E3, g (P q) = q ∧ ContinuousOn g (ball (P q) (t / 4)) ∧
        ∀ y ∈ ball (P q) (t / 4), g y ∈ G ∧ P (g y) = y) →
    μ ({x ∈ S | P x ∈ D} \ tubeSlabWhole G P D) ≤ E (B / t ^ 2) * μ V := by
  obtain ⟨B,hB,h⟩ := tube_slab_remainder_scale
  refine ⟨B,hB,?_⟩
  intro S Z G P p R t hs hmg hp hloc hreg hgs ht hR D A V hd hchart
  simpa only [one_pow,mul_one] using h (Z := Z) hs hmg hp hloc hreg hgs ht hR hd hchart


end RemovableSingularityLean.OneSidedCurvature
