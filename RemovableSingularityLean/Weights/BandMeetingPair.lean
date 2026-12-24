/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMeetingTerm
public import RemovableSingularityLean.Weights.BandMeetingVelocity
public import RemovableSingularityLean.Weights.BandMeetingValue
public import RemovableSingularityLean.Weights.BandMeetingStop
import Mathlib.Tactic.Ring

/-!
# Pairing the two oriented contributions of a single meeting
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

theorem band_meeting_pair (hf : bandFrame S M δ i x p n s a)
    (hb : b ∈ s) (hc : c ∈ s) (hp : 0 < b) (hq : c < 0) (ht : 0 < T)
    (m k : ℝ → ℝ) (θ : ℝ) (P : Bilin) (Y : ℝ → E3) :
    let G := bandMeetingTerm s a m k θ T x P Y
    let u := fun z => (0 - a c z) / (a b z - a c z)
    G b c + G c b =
      if (b,c) ∈ switchPairs s 0 T then
        -2 * P (bandSwitchDrop s m k θ (b,c) • (Y b - Y c))
          (bandRaise x (fderiv ℝ u x))
      else 0 := by
  intro G u
  have ha := hf.2.2.2.2.2.2.2.2.2.1
  have hd := hf.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁ := (hd b hb).1.continuousAt
  have h₂ := (hd c hc).1.continuousAt
  have hb' := hp.trans_eq (ha b hb).symm
  have hc' := (ha c hc).trans_lt hq
  have hu : ContinuousAt u x :=
    (continuousAt_const.sub h₂).div (h₁.sub h₂) (sub_pos.mpr (hc'.trans hb')).ne'
  have hu' : u x = (0-c)/(b-c) := by unfold u; rw [ha b hb,ha c hc]
  obtain ⟨hl,hr⟩ := band_meeting_velocity h₁ h₂ hb' hc'
  obtain ⟨hl',hr'⟩ := band_meeting_stop (ha b hb) (ha c hc) hp hq ht
  obtain ⟨hv,hw⟩ := band_meeting_value (a := fun z => a z x) ha hb hc hp hq m k θ
  have hm : (b,c) ∈ switchPairs s 0 T ↔ u x ∈ Ioo (1/4) (3/4) ∧ b-c < T := by
    rw [hu']
    simp only [switchPairs,Finset.mem_filter,Finset.mem_product,hb,hc,hp,hq,true_and]
  unfold G bandMeetingTerm
  dsimp only
  simp only [hl',hr',hl,hr,hm]
  by_cases h : b-c < T
  · rw [ite_eq_left h,ite_eq_left h]
    unfold bandLabelMeet
    rw [hv,hw]
    change 2 * _ * P _ (bandRaise x (fderiv ℝ (bandClipBias u) x)) +
      2 * _ * P _ (bandRaise x (-fderiv ℝ (bandClipBias u) x)) = _
    rw [band_clip_bias hu]
    by_cases h' : u x ∈ Ioo (1/4) (3/4)
    · rw [ite_eq_left h',ite_eq_left ⟨h',h⟩,map_smul,map_sub,smul_apply,smul_eq_mul,
        sub_apply,map_neg,map_neg]
      ring
    · simp only [h',false_and,ite_false,neg_zero,map_zero,mul_zero,add_zero]
  · simp only [h,and_false,ite_false,add_zero]

end RemovableSingularityLean.Weights
