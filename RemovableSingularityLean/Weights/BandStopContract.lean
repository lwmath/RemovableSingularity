/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandStopTrace
public import RemovableSingularityLean.Weights.BandClippedTerminal
import Mathlib.Tactic.Ring

/-!
# Pairing the terminal trace with the raised separation gradient

§6. The signed contraction agrees with the clipped
terminal contribution previously estimated on the exceptional set.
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

theorem band_stop_contract (hf : bandFrame S M δ i x p n s a)
    (m k : ℝ → ℝ) (θ T : ℝ) (P : Bilin) (Y : ℝ → E3)
    (hy : y ∈ terminalAtoms s 0 T) :
    let E := fun y => if bandTerminalBias a T y x ∈ Ioo (1/4) (3/4) then
      bandTerminalTerm P Y a x s m k θ T y else 0
    (-P (Y y) (bandRaise x (bandStopTrace s a m k θ T y x))) = E y := by
  intro E
  rw [bandStopTrace,ite_eq_left hy,band_clip_terminal hf hy]
  unfold E
  by_cases hu : bandTerminalBias a T y x ∈ Ioo (1/4) (3/4)
  · rw [ite_eq_left hu,ite_eq_left hu]
    unfold bandTerminalTerm
    dsimp only
    simp only [map_smul,smul_apply,smul_eq_mul]
    ring
  · rw [ite_eq_right hu,ite_eq_right hu]
    simp

theorem band_stop_total (hf : bandFrame S M δ i x p n s a)
    (m k : ℝ → ℝ) (θ T : ℝ) (P : Bilin) (Y : ℝ → E3) :
    let E := fun y => if bandTerminalBias a T y x ∈ Ioo (1/4) (3/4) then
      bandTerminalTerm P Y a x s m k θ T y else 0
    (∑ y ∈ s with y ≠ 0, -P (Y y) (bandRaise x (bandStopTrace s a m k θ T y x))) =
      ∑ y ∈ terminalAtoms s 0 T, E y := by
  intro E
  have hs : terminalAtoms s 0 T ⊆ s.filter (fun y => y ≠ 0) := by
    intro y hy
    obtain ⟨hy,hne,_⟩ := mem_terminalAtoms.mp hy
    exact Finset.mem_filter.mpr ⟨hy,hne⟩
  refine Eq.trans (Finset.sum_subset hs ?_).symm
    (Finset.sum_congr rfl fun y hy => band_stop_contract hf m k θ T P Y hy)
  intro y _ h
  simp [bandStopTrace,h]

end RemovableSingularityLean.Weights
