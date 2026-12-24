/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMeetingTotal
public import RemovableSingularityLean.Weights.BandSwitchIdentity
import Mathlib.Tactic.Ring

/-!
# Splitting the paired trace into the two mass rectangles

§6. The actual derivative has the positive kernel
term and the signed derivative-of-kernel term.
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

theorem band_meeting_split (hx : 0 < ‖x‖) (hf : bandFrame S M δ i x p n s a)
    (ht : 0 < T) (hm : ∀ z ∈ s, 0 < m z) (hk : ContDiff ℝ 1 k)
    (hi : Integrable k) (hd : Integrable (deriv k)) (θ : ℝ) (P : Bilin) :
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let U := fun b => bandSwitchFactor P Y b * switchRectangle s m k θ b
    let R := fun b => bandSwitchFactor P Y b * switchRectangle s m (deriv k) θ b
    (∑ y ∈ s with y ≠ 0, -P (Y y) (bandRaise x (bandMeetingTrace s a m k θ T y x))) =
      (∑ b ∈ switchPairs s 0 T, U b) + ∑ b ∈ switchPairs s 0 T, R b := by
  intro Y U R
  rw [band_meeting_total hf ht m k θ P Y,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h0 := hf.2.2.2.2.2.2.2.1
  have he := (band_switch_bias hx hf hb).fderiv
  unfold U R
  dsimp only
  rw [he,map_smul,map_sub,band_switch_drop hm h0 hb hk hi hd θ,map_smul,smul_apply,smul_eq_mul,
    map_smul,smul_eq_mul]
  rw [← map_sub P, map_sub (bandRaise x)]
  change -2 * (_ * (_ * P (Y b.1-Y b.2) (Y b.2-Y b.1))) = _
  rw [← neg_sub (Y b.1),map_neg]
  unfold bandSwitchFactor
  dsimp only
  ring

end RemovableSingularityLean.Weights
