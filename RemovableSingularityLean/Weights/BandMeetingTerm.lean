/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelTraceSplit
import Mathlib.Tactic.Ring

/-!
# The contribution of one directed meeting in the trace contraction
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

@[expose] noncomputable def bandMeetingTerm (s : Finset ℝ) (a : ℝ → E3 → ℝ)
    (m k : ℝ → ℝ) (θ T : ℝ) (x : E3) (P : Bilin) (Y : ℝ → E3) (y b : ℝ) : ℝ :=
  let l := bandLabelMeet a y b
  if l x < bandLabelStop a T y x then
    2 * bandSideChange s (fun c => a c x) m k θ y b (l x) *
      P (Y y) (bandRaise x (fderiv ℝ (bandClipBias l) x))
  else 0

theorem band_meeting_term (s : Finset ℝ) (a : ℝ → E3 → ℝ) (m k : ℝ → ℝ)
    (θ T : ℝ) (x : E3) (P : Bilin) (Y : ℝ → E3) (y : ℝ) :
    (-P (Y y) (bandRaise x (bandMeetingTrace s a m k θ T y x))) =
      ∑ b ∈ bandOpposite s y, bandMeetingTerm s a m k θ T x P Y y b := by
  unfold bandMeetingTerm bandMeetingTrace
  dsimp only
  rw [← Finset.sum_filter,map_smul,map_sum,map_smul,map_sum,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul,map_smul,smul_eq_mul]
  ring

end RemovableSingularityLean.Weights
