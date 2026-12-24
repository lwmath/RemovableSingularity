/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSliceLip
public import RemovableSingularityLean.Weights.BandEndpointLip
public import RemovableSingularityLean.Weights.BandLabelSmooth

/-!
# Local Lipschitz continuity of the averaged coefficient

§6. Split at the clipped stop and at the finitely many
clipped meetings, retaining the zero length slices.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

private theorem slice_lip_sum {g : ℝ → E3 → ℝ}
    (hg : ∀ b ∈ s, ∃ (K : ℝ≥0) (V : Set E3), V ∈ 𝓝 x ∧ LipschitzOnWith K (g b) V) :
    ∃ (K : ℝ≥0) (V : Set E3), V ∈ 𝓝 x ∧ LipschitzOnWith K (fun z => ∑ b ∈ s, g b z) V := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,univ,univ_mem,(LipschitzWith.const (0:ℝ)).lipschitzOnWith⟩
  | @insert b s hb ih =>
    obtain ⟨A,U,hu,hA⟩ := hg b (Finset.mem_insert_self _ _)
    obtain ⟨B,V,hv,hB⟩ := ih (fun c h => hg c (Finset.mem_insert_of_mem h))
    simp_rw [Finset.sum_insert hb]
    exact ⟨A+B,U ∩ V,inter_mem hu hv,
      (hA.mono inter_subset_left).add (hB.mono inter_subset_right)⟩

theorem band_label_average_lip {W : E3 → ℝ} {y : ℝ} {k : ℝ → ℝ}
    (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hy : y ∈ s) (hne : y ≠ 0) (hk : Continuous k) (hi : Integrable k)
    (θ : ℝ) (ht : 0 < T) :
    ∃ (K : ℝ≥0) (V : Set E3), V ∈ 𝓝 x ∧
      LipschitzOnWith K (bandLabelAverage s W p n a k θ T y) V := by
  let w := fun b z => bandMass W (p z) (n z) (a b z)
  have hc := hf.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 := hf.2.2.2.2.2.2.2.1
  have hid := hf.2.2.2.2.2.2.2.2.2.1
  have hd (c) (hb : c ∈ s) : ContDiffAt ℝ 1 (w c) x :=
    hreg _ _ (hc c hb).2.1 (hc c hb).2.2.1 (hc c hb).2.2.2
  have hp (c) (hb : c ∈ s) : 0 < w c x :=
    hw (bandHit p n a c x) (hc c hb).2.2.2
  obtain ⟨⟨U,hu,ho,hs⟩,hg⟩ := band_label_smooth h0 hy hne (hc y hy).1
    ((hid y hy).trans_ne hne) hd hp hk hi θ
  obtain ⟨hl,hm⟩ := band_endpoint_lip (fun c hb => (hc c hb).1) hid T hy hne
  let h := bandLabelStop a T y
  let g := fun b z => bandSideChange s (fun c => a c z) (fun c => w c z) k θ y b
  obtain ⟨A,R,hr,hA⟩ := band_slice_lip (a := fun _ => 0) (b := h) hu ho hs (by
    rw [band_initial_lower]
    exact ⟨0,univ,univ_mem,(LipschitzWith.const _).lipschitzOnWith⟩) hl
  obtain ⟨B,V,hv,hB⟩ := slice_lip_sum (x := x) (s := bandOpposite s y)
    (g := fun b z => bandSlice (bandLabelMeet a y b z) (h z) (g b z)) (by
      intro b hb
      obtain ⟨D,hD,ho',hc'⟩ := hg b hb
      exact band_slice_lip hD ho' hc' (hm b hb) hl)
  have he := band_label_average hf hw hreg hy hne hi θ ht
  refine ⟨A+B,(R ∩ V) ∩ _,inter_mem (inter_mem hr hv) he,?_⟩
  have H := (hA.mono (s := R ∩ V) inter_subset_left).add (hB.mono inter_subset_right)
  intro z hz z' hz'
  rw [hz.2.2,hz'.2.2]
  exact H hz.1 hz'.1

end RemovableSingularityLean.Weights
