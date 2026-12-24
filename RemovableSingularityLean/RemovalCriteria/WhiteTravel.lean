/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteFlow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness and gluing for radial trajectories

Use half the squared radius as absolute time. Solutions through one
point agree wherever both are defined, including when their ambient
extensions were made in different defining equations.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry

local notation "q" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {S : Set E3} {hs : embedded_surface S} {x y z : E3} {R : ℝ}
local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)

/-- Two points linked by a single trajectory in the given window. -/
@[expose] def whiteTravel (hs : embedded_surface S) (R : ℝ) (x y : E3) : Prop :=
  ∃ (I : Set ℝ) (γ : ℝ → E3), IsOpen I ∧ IsPreconnected I ∧
    q x ∈ I ∧ q y ∈ I ∧ γ (q x) = x ∧ γ (q y) = y ∧
    ∀ t ∈ I, γ t ∈ S ∩ closedBall (0 : E3) R ∧ q (γ t) = t ∧ HasDerivAt γ (whiteVelocity hs (γ t)) t

private theorem white_trajectory_eq (hz : surface_critical S 0 R q = ∅)
    {I : Set ℝ} {γ η : ℝ → E3} (ho : IsOpen I) (hi : IsPreconnected I)
    (hg : ∀ t ∈ I, γ t ∈ W ∧ HasDerivAt γ (whiteVelocity hs (γ t)) t)
    (hh : ∀ t ∈ I, η t ∈ W ∧ HasDerivAt η (whiteVelocity hs (η t)) t)
    {a : ℝ} (ha : a ∈ I) (he : γ a = η a) : EqOn γ η I := by
  have step (t : ℝ) (ht : t ∈ I) : ∀ᶠ u in 𝓝[I] t, γ t = η t ↔ γ u = η u := by
    have hc := (hg t ht).2.continuousAt
    have hd := (hh t ht).2.continuousAt
    by_cases h : γ t = η t
    · obtain ⟨_, Z, hZ, hp⟩ := white_velocity_patch hs (hg t ht).1 hz
      obtain ⟨K, U, hu, hl⟩ := hZ.exists_lipschitzOnWith
      have aux (δ : ℝ → E3) (hd' : δ t = γ t)
          (hδ : ∀ u ∈ I, δ u ∈ W ∧ HasDerivAt δ (whiteVelocity hs (δ u)) u) :
          ∀ᶠ u in 𝓝 t, HasDerivAt δ (Z (δ u)) u ∧ δ u ∈ U := by
        have hlim : Tendsto δ (𝓝 t) (𝓝 (γ t)) := by
          simpa only [hd'] using (hδ t ht).2.continuousAt.tendsto
        filter_upwards [ho.mem_nhds ht, hlim hu, hlim.eventually hp] with u hu' hU hpu
        rw [hpu.2.2.2.2 (hδ u hu').1.1]
        exact ⟨(hδ u hu').2, hU⟩
      have heq : γ =ᶠ[𝓝 t] η := ODE_solution_unique_of_eventually
        (v := fun _ => Z) (s := fun _ => U) (Eventually.of_forall fun _ => hl)
        (aux γ rfl hg) (aux η h.symm hh) h
      exact (heq.filter_mono nhdsWithin_le_nhds).mono fun _ hu' => iff_of_true h hu'
    · have hne := (hc.ne_iff_eventually_ne hd).mp h
      exact (hne.filter_mono nhdsWithin_le_nhds).mono fun _ hu' => iff_of_false h hu'
  intro b hb
  exact (hi.induction₂' (fun s t => γ s = η s → γ t = η t)
    (fun t ht => (step t ht).mono fun _ h => ⟨h.mp, h.mpr⟩)
    (fun _ _ _ _ _ _ h h' => h' ∘ h) ha hb) he

theorem whiteTravel.symm (h : whiteTravel hs R x y) : whiteTravel hs R y x := by
  obtain ⟨I, γ, ho, hi, hx, hy, hx', hy', hγ⟩ := h
  exact ⟨I, γ, ho, hi, hy, hx, hy', hx', hγ⟩

/-- Concatenation is valid in either time direction. -/
theorem whiteTravel.trans (h : whiteTravel hs R x y)
    (h' : whiteTravel hs R y z) (hz : surface_critical S 0 R q = ∅) :
    whiteTravel hs R x z := by
  classical
  obtain ⟨I, γ, ho, hi, hx, hy, hx', hy', hγ⟩ := h
  obtain ⟨J, η, ho', hj, hy₀, hz₀, hy₁, hz₁, hη⟩ := h'
  have he : EqOn γ η (I ∩ J) := white_trajectory_eq (hs := hs) hz (ho.inter ho')
    (hi.ordConnected.inter hj.ordConnected).isPreconnected
    (fun t ht => ⟨(hγ t ht.1).1, (hγ t ht.1).2.2⟩)
    (fun t ht => ⟨(hη t ht.2).1, (hη t ht.2).2.2⟩) ⟨hy, hy₀⟩ (hy'.trans hy₁.symm)
  let χ := I.piecewise γ η
  have hI : EqOn χ γ I := fun t ht => piecewise_eq_of_mem _ _ _ ht
  have hJ : EqOn χ η J := by
    intro t ht
    by_cases ht' : t ∈ I
    · exact (hI ht').trans (he ⟨ht', ht⟩)
    exact piecewise_eq_of_notMem _ _ _ ht'
  refine ⟨I ∪ J, χ, ho.union ho', hi.union _ hy hy₀ hj,
    Or.inl hx, Or.inr hz₀, (hI hx).trans hx', (hJ hz₀).trans hz₁, ?_⟩
  rintro t (ht | ht)
  · rw [hI ht]
    exact ⟨(hγ t ht).1, (hγ t ht).2.1, (hγ t ht).2.2.congr_of_eventuallyEq
      (eventually_of_mem (ho.mem_nhds ht) fun _ hu => hI hu)⟩
  · rw [hJ ht]
    exact ⟨(hη t ht).1, (hη t ht).2.1, (hη t ht).2.2.congr_of_eventuallyEq
      (eventually_of_mem (ho'.mem_nhds ht) fun _ hu => hJ hu)⟩

theorem whiteTravel.unique (h : whiteTravel hs R x y)
    (h' : whiteTravel hs R x z) (hz : surface_critical S 0 R q = ∅)
    (he : q y = q z) : y = z := by
  obtain ⟨_, γ, _, _, _, _, hy, hz', _⟩ := h.symm.trans h' hz
  exact hy.symm.trans ((congrArg γ he).trans hz')

end RemovableSingularityLean.RemovalCriteria
