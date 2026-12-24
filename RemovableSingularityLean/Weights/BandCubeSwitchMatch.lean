/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeSwitch
public import RemovableSingularityLean.Weights.BandCubeFrameGerm
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import Mathlib.Tactic.Linarith

/-!
# Transporting the exchange sum to a patch

§6. For a pair strictly before the cap both atoms and
every label strictly between them are retained. The order of the
other labels is immaterial.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory OrderedLine Finset LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s r : Finset ℝ} {a b m w g : ℝ → ℝ} {T : ℝ} {Y V : ℝ → E3}

private theorem band_cube_switch_mass (hb : InjOn b s)
    (hr : r = (s.filter (fun y => |b y| ≤ T)).image b)
    (hm : ∀ y ∈ s, |b y| ≤ T → w (b y) = m y)
    {i j : ℝ} (hi : 0 < b i) (hj : b j < 0) (hd : b i - b j < T) :
    switchMass r w (b i,b j) = ∑ z ∈ s with b j < b z ∧ b z < b i, m z := by
  unfold switchMass
  rw [hr,Finset.filter_image,Finset.sum_image (hb.mono (Finset.coe_subset.mpr
    ((filter_subset _ _).trans (filter_subset _ _)))),filter_filter]
  have hc (z) (h : b j < b z ∧ b z < b i) : |b z| ≤ T :=
    abs_le.mpr ⟨by linarith only [h.1,hd,hi],by linarith only [h.2,hd,hj]⟩
  refine sum_congr (filter_congr fun z _ => ?_) (fun z hz => ?_)
  · exact ⟨fun h => h.2,fun h => ⟨hc z h,h⟩⟩
  exact hm z (mem_filter.mp hz).1 (hc z (mem_filter.mp hz).2)

theorem band_cube_switch_relabel (hb : InjOn b s) (h₀ : b 0 = 0)
    (hr : r = (s.filter (fun y => |b y| ≤ T)).image b)
    (hm : ∀ y ∈ s, |b y| ≤ T → w (b y) = m y)
    (hY : ∀ y ∈ s, |b y| ≤ T → y ≠ 0 → V (b y) = Y y)
    (P : Bilin) (g : ℝ → ℝ) (θ : ℝ) :
    (∑ j ∈ switchPairs r 0 T, bandSwitchFactor P V j * switchRectangle r w g θ j) =
      bandCubeSwitch s b m g θ T P Y := by
  let L := s.filter (fun y => |b y| ≤ T)
  have he : InjOn b L := hb.mono (Finset.coe_subset.mpr (filter_subset _ _))
  have hs : L ⊆ s := filter_subset _ _
  let f := fun y z => if 0 < y ∧ z < 0 ∧ (0-z)/(y-z) ∈ Ioo (1/4:ℝ) (3/4) ∧ y-z < T then
      bandSwitchFactor P V (y,z) * switchRectangle r w g θ (y,z) else 0
  have heq : (∑ j ∈ switchPairs r 0 T, bandSwitchFactor P V j * switchRectangle r w g θ j) =
      ∑ i ∈ L, ∑ j ∈ L, f (b i) (b j) := by
    rw [switchPairs,sum_filter,sum_product]
    change (∑ y ∈ r, ∑ z ∈ r, f y z) = _
    conv_lhs => arg 1; rw [hr]
    rw [Finset.sum_image he]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => arg 1; rw [hr]
    rw [Finset.sum_image he]
  have hcut (i j) (hi : 0 < b i) (hj : b j < 0) (hd : b i-b j < T) :
      |b i| ≤ T ∧ |b j| ≤ T := by
    rw [abs_of_pos hi,abs_of_neg hj]
    constructor <;> linarith only [hi,hj,hd]
  have hout (i j) (h : ¬ (|b i| ≤ T ∧ |b j| ≤ T)) : f (b i) (b j) = 0 := by
    unfold f
    split
    next H => exact (h (hcut i j H.1 H.2.1 H.2.2.2)).elim
    rfl
  have hsum : (∑ i ∈ L, ∑ j ∈ L, f (b i) (b j)) = ∑ i ∈ s, ∑ j ∈ s, f (b i) (b j) := by
    refine (sum_congr rfl (fun i (_ : i ∈ L) => sum_subset hs (fun j hj hnj =>
      hout i j (fun h => hnj (mem_filter.mpr ⟨hj,h.2⟩))))).trans ?_
    exact sum_subset hs fun i hi hni => sum_eq_zero fun j _ =>
      hout i j (fun h => hni (mem_filter.mpr ⟨hi,h.1⟩))
  rw [heq,hsum]
  unfold bandCubeSwitch
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  unfold f
  split
  next h =>
    obtain ⟨h₁,h₂⟩ := hcut i j h.1 h.2.1 h.2.2.2
    have hi' : i ≠ 0 := fun h' => h.1.ne' ((congrArg b h').trans h₀)
    have hj' : j ≠ 0 := fun h' => h.2.1.ne ((congrArg b h').trans h₀)
    simp only [bandSwitchFactor,hY i hi h₁ hi',hY j hj h₂ hj',switchRectangle,
      hm i hi h₁,hm j hj h₂,band_cube_switch_mass hb hr hm h.1 h.2.1 h.2.2.2,
      bandCubeRectangle,h,true_and,ite_true]
  next h => simp only [h,ite_false]

end RemovableSingularityLean.Weights
