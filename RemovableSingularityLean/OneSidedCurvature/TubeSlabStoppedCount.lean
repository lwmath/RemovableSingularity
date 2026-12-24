/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabPatch
import RemovableSingularityLean.OneSidedCurvature.TubeSlabCount
import Mathlib.Tactic.Positivity

/-!
# Disjoint stopped patches on each fiber

§4. For two starting points in one fiber the two lifted
domains have a convex intersection containing the base point.
A common point of the stopped patches forces agreement there,
so distinct starting points account for disjoint patches.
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

theorem tube_slab_stopped_count :
    ∃ c : ℝ, 0 < c ∧ ∀ {S Z M G : Set E3} {P : E3 → Plane} {p : Plane} {R t : ℝ},
    LipschitzWith 1 P →
    (∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z) →
    (∀ {D : Set Plane} {u : Plane → E3}, IsOpen D → ContinuousOn u D →
      (∀ y ∈ D, u y ∈ G ∧ P (u y) = y) →
      ∀ y ∈ D, ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2) →
    G ⊆ S → 0 < t → t ≤ R →
    let D := ball p R
    let A := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E t}
    let V := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E (6 * t)}
    (∀ q ∈ S, P q ∈ D → q ∉ A →
      ∃ g : Plane → E3, g (P q) = q ∧ ContinuousOn g (ball (P q) (t / 4)) ∧
        ∀ y ∈ ball (P q) (t / 4), g y ∈ G ∧ P (g y) = y) →
    (∀ x ∈ M, x ∈ S ∧ x ∉ A ∧ P x ∈ D ∧ ¬(∃ u : Plane → E3, u (P x) = x ∧ ContinuousOn u D ∧ ∀ y ∈ D, u y ∈ G ∧ P (u y) = y)) →
    ∀ y : Plane, ∀ B : Finset E3, (↑B : Set E3) ⊆ {x ∈ M | P x = y} →
      B.card * E (c * (t / 1024) ^ 2) ≤ μ V := by
  classical
  obtain ⟨c,hc,hcount⟩ := tube_slab_count
  refine ⟨c,hc,?_⟩
  intro S Z M G P p R t hp hloc hreg hgs ht hR D A V hchart hfar y
  let L := {x ∈ M | P x = y}
  choose! T u K hconv hpx hx hu hm hsub hK hv hproj using
    fun x (h : x ∈ L) => tube_slab_patch (Z := Z) hloc hreg hgs ht hR hchart
      (hfar x h.1).1 (hfar x h.1).2.1 (hfar x h.1).2.2.1 (hfar x h.1).2.2.2
  refine hcount (A := L) (K := K) hp (by positivity)
    (fun x hx' => ⟨hK x hx',hv x hx',hproj x hx'⟩) ?_
  intro x hx' z hz hne
  refine disjoint_left.mpr ?_
  intro q hq hq'
  obtain ⟨a,ha,ha'⟩ := hsub x hx' hq
  obtain ⟨b,hb,hb'⟩ := hsub z hz hq'
  have hab : a = b := by
    rw [← (hm x hx' a ha).2,← (hm z hz b hb).2,ha',hb']
  subst b
  have heq : EqOn (u x) (u z) (T x ∩ T z) :=
    tube_slab_unique hloc ((hconv x hx').inter (hconv z hz))
      ((hu x hx').mono inter_subset_left) ((hu z hz).mono inter_subset_right)
      (fun a h => hm x hx' a h.1) (fun a h => hm z hz a h.2)
      (show a ∈ T x ∩ T z from ⟨ha,hb⟩) (ha'.trans hb'.symm)
  have he : P x = P z := hx'.2.trans hz.2.symm
  have hxz : P x ∈ T x ∩ T z := ⟨hpx x hx',he.symm ▸ hpx z hz⟩
  exact hne ((hx x hx').symm.trans ((heq hxz).trans ((congrArg (u z) he).trans (hx z hz))))


end RemovableSingularityLean.OneSidedCurvature
