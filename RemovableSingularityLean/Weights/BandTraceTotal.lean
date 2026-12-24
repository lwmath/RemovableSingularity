/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelTraceSplit
public import RemovableSingularityLean.Weights.BandStopContract

/-!
# Separating the signed terminal total from all strict meetings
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

theorem band_trace_total (hf : bandFrame S M δ i x p n s a)
    (ht : 0 < T) (hr : ∀ y ∈ s, y ≠ 0 → bandLabelRegular s a T y x)
    (w : ℝ → E3 → ℝ) (k : ℝ → ℝ) (θ : ℝ) (P : Bilin) (Y : ℝ → E3) :
    let m := fun b => w b x
    let E := fun y => if bandTerminalBias a T y x ∈ Ioo (1/4) (3/4) then
      bandTerminalTerm P Y a x s m k θ T y else 0
    (∑ y ∈ s with y ≠ 0, -P (Y y) (bandRaise x (bandLabelTrace s a w k θ T y x))) =
      (∑ y ∈ terminalAtoms s 0 T, E y) +
      ∑ y ∈ s with y ≠ 0, -P (Y y) (bandRaise x (bandMeetingTrace s a m k θ T y x)) := by
  intro m E
  have he : (∑ y ∈ s with y ≠ 0, -P (Y y) (bandRaise x (bandStopTrace s a m k θ T y x))) =
      ∑ y ∈ terminalAtoms s 0 T, E y := band_stop_total hf m k θ T P Y
  rw [← he,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
  have ha := hf.2.2.2.2.2.2.2.2.2.1
  have h0 := hf.2.2.2.2.2.2.2.1
  have hc := hf.2.2.2.2.2.2.2.2.2.2.2.1
  rw [band_label_trace_split ha h0 hy hne (fun c h => (hc c h).1.continuousAt) ht
    (hr y hy hne) w k θ,map_add,map_add,neg_add]

end RemovableSingularityLean.Weights
