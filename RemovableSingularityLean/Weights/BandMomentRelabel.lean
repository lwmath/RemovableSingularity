/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelAverage
import RemovableSingularityLean.Weights.BandLabels
import Mathlib.Order.Filter.Finite

/-!
# The coefficients after moving the center

A change of labels preserves the whole jump, including the sum of
the masses of the strictly earlier entries. Only hits outside the
cutoff can be discarded. Their coefficients vanish locally.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set OrderedLine MeasureTheory
open scoped Topology

variable {s r : Finset ℝ} {a : ℝ → E3 → ℝ} {e : ℝ → ℝ} {T : ℝ}
  {W : E3 → ℝ} {p q n : E3 → E3} {S : Set E3} {z : E3}

private theorem band_moment_label (hT : 0 < T) (hr : 0 ∈ r) (he : e 0 = 0)
    (hi : StrictMonoOn e r) (hs : ∀ b ∈ r, e b ∈ s)
    (hret : ∀ y ∈ s, |a y z| ≤ T → y ∈ r.image e)
    (hp : p z = z) (hq : q z = z) (κ : ℝ → ℝ) (θ : ℝ) {b : ℝ} (hb : b ∈ r) (hne : b ≠ 0) :
    bandLabelAverage s W p n a κ θ T (e b) z =
      bandLabelAverage r W q (n ∘ q) (fun c => a (e c) ∘ q) κ θ T b z := by
  have he' : e b ≠ 0 := (hi.injOn.ne hb hr hne).trans_eq he
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [band_label_value (hs _ hb) he',band_label_value hb hne]
  simp only [Function.comp_apply,hp,hq]
  by_cases ht : entryTime 0 (a (e b) z) u < T
  · rw [ite_eq_left ht,ite_eq_left ht]
    let t := entryTime 0 (a (e b) z) u
    let d := fun y => entryTime 0 (a y z) u
    have hh : s.filter (fun y => d y < t) = (r.filter (fun c => d (e c) < t)).image e := by
      ext y
      constructor
      · intro hy
        obtain ⟨hy,hlt⟩ := Finset.mem_filter.mp hy
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp (hret y hy
          (band_entry_bound hT.le (hlt.trans ht).le))
        exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hlt⟩,rfl⟩
      intro hy
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hc,hlt⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hs _ hc,hlt⟩
    unfold d t at hh
    rw [hh,Finset.sum_image (hi.injOn.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  rw [ite_eq_right ht,ite_eq_right ht]

theorem band_moment_weights (hT : 0 < T) (hr : 0 ∈ r) (he : e 0 = 0)
    (hi : StrictMonoOn e r) (hs : ∀ b ∈ r, e b ∈ s)
    (ha : ∀ y ∈ s, ContinuousAt (a y) z)
    (hret : ∀ y ∈ s, |a y z| ≤ T → y ∈ r.image e)
    (hp : ∀ᶠ u in 𝓝[S] z, p u = u) (hq : ∀ᶠ u in 𝓝[S] z, q u = u)
    (n : E3 → E3) (W : E3 → ℝ) (κ : ℝ → ℝ) (θ : ℝ) :
    let w := bandLabelAverage s W p n a κ θ T
    let v := bandLabelAverage r W q (n ∘ q) (fun c => a (e c) ∘ q) κ θ T
    ∀ᶠ u in 𝓝[S] z, (∀ b ∈ r, b ≠ 0 → w (e b) u = v b u) ∧
      ∀ y ∈ s, y ≠ 0 → y ∉ r.image e → w y u = 0 := by
  intro w v
  have h : ∀ᶠ u in 𝓝 z, ∀ y ∈ s, |a y u| ≤ T → y ∈ r.image e := by
    refine (Finset.eventually_all s).mpr fun y hy => ?_
    by_cases h : y ∈ r.image e
    · exact Eventually.of_forall fun _ _ => h
    have h' : T < |a y z| := lt_of_not_ge (fun hu => h (hret y hy hu))
    exact ((ha y hy).abs.eventually (lt_mem_nhds h')).mono fun _ ht hu => (ht.not_ge hu).elim
  filter_upwards [hp,hq,nhdsWithin_le_nhds h] with u hu hv h'
  refine ⟨fun _ hb hne => band_moment_label hT hr he hi hs h' hu hv κ θ hb hne,?_⟩
  intro y hy hne hny
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun b => ?_
  have hno : ¬ entryTime 0 (a y u) b < T :=
    fun ht => hny (h' y hy (band_entry_bound hT.le ht.le))
  change bandLabel s W p n a κ θ T y b u = 0
  rw [band_label_value hy hne]
  exact ite_eq_right hno

end RemovableSingularityLean.Weights