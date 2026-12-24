/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMeetingPair
public import RemovableSingularityLean.Weights.BandMeetingReindex

/-!
# Summing the exchange contributions of the actual label derivatives
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y b c : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}
open InnerProductSpace
variable {F : E3 → E3 → ℝ} {ν : E3} {V Z : ℝ → E3} {ε B : ℝ}

theorem band_meeting_total (hf : bandFrame S M δ i x p n s a)
    (ht : 0 < T) (m k : ℝ → ℝ) (θ : ℝ) (P : Bilin) (Y : ℝ → E3) :
    let V := fun b : ℝ × ℝ =>
      -2 * P (bandSwitchDrop s m k θ b • (Y b.1 - Y b.2))
        (bandRaise x (fderiv ℝ (fun z => (0-a b.2 z)/(a b.1 z-a b.2 z)) x))
    (∑ y ∈ s with y ≠ 0, -P (Y y) (bandRaise x (bandMeetingTrace s a m k θ T y x))) =
      ∑ b ∈ switchPairs s 0 T, V b := by
  intro V
  let R := (s ×ˢ s).filter fun b => 0 < b.1 ∧ b.2 < 0
  have hs : switchPairs s 0 T ⊆ R := by
    intro b hb
    obtain ⟨hb,hp,hq,_⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hb,hp,hq⟩
  have he : (R.filter fun b => b ∈ switchPairs s 0 T) = switchPairs s 0 T := by
    ext b
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun h => hs h
  refine Eq.trans (Finset.sum_congr rfl fun y _ => band_meeting_term s a m k θ T x P Y y) ?_
  rw [band_meeting_reindex]
  refine Eq.trans (b := ∑ b ∈ R, if b ∈ switchPairs s 0 T then V b else 0) ?_ ?_
  · refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hb,hp,hq⟩ := Finset.mem_filter.mp hb
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hb
    exact band_meeting_pair hf h₁ h₂ hp hq ht m k θ P Y
  · rw [← Finset.sum_filter,he]

end RemovableSingularityLean.Weights
