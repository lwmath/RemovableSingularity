/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabel
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Order.Filter.Finite

/-!
# Preservation of label order on the moving frame
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}
open InnerProductSpace
variable {F : E3 → E3 → ℝ} {ν : E3} {V Z : ℝ → E3} {ε B : ℝ}

theorem band_label_order (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W) :
    ∀ᶠ z in 𝓝 x, StrictMonoOn (fun b => a b z) s ∧ a 0 z = 0 ∧
      ∀ b ∈ s, 0 < bandMass W (p z) (n z) (a b z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,hz,hc,_⟩ := hf
  have ho : ∀ᶠ z in 𝓝 x, ∀ b ∈ s, ∀ c ∈ s, b < c → a b z < a c z := by
    refine (Finset.eventually_all _).mpr fun b hb => (Finset.eventually_all _).mpr fun c hd => ?_
    by_cases h : b < c
    · have he : a b x < a c x := by rwa [ha b hb,ha c hd]
      exact ((hc b hb).1.continuousAt.eventually_lt (hc c hd).1.continuousAt he).mono
        fun _ h' _ => h'
    exact Eventually.of_forall fun _ h' => (h h').elim
  have hp : ∀ᶠ z in 𝓝 x, ∀ b ∈ s, 0 < bandMass W (p z) (n z) (a b z) := by
    refine (Finset.eventually_all _).mpr fun b hb => ?_
    obtain ⟨_,hd,he,hr⟩ := hc b hb
    exact (hreg _ _ hd he hr).continuousAt.eventually (lt_mem_nhds (hw _ hr))
  filter_upwards [ho,hz,hp] with z h h' h''
  exact ⟨fun _ hb _ hd => h _ hb _ hd,h',h''⟩

end RemovableSingularityLean.Weights
