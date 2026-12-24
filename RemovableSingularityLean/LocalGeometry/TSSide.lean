/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TSTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The two open sides

§2. A compatible family of local signs labels the complement
by two open sets. Both signs occur arbitrarily close to each regular
zero, so the common boundary in the domain is the whole surface.
Neither side is asserted to be connected.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology Manifold

variable {S U : Set E3} {x : E3} {f : E3 → E3 → ℝ} {d : E3 → Bool}

private noncomputable def tsLabel (f : E3 → E3 → ℝ) (d : E3 → Bool) (x : E3) : Bool :=
  d x ^^ decide (0 < f x x)

variable (ho : IsOpen U) (hf : ∀ x ∈ U, defines_surface_at 2 (f x) S x)
  (hd : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, (d y ^^ tsFlip S (f y) (f x) y) = d x)

include hd in
private theorem ts_label_local (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∉ S → tsLabel f d y = (d x ^^ decide (0 < f x y)) := by
  have he (a b c : Bool) : (a ^^ b) = ((a ^^ (b ^^ c)) ^^ c) := by decide +revert
  filter_upwards [hd x hx] with y hy h
  simp only [tsFlip, h, ↓reduceIte] at hy
  rw [← hy]
  exact he _ _ _

private def tsRegion (U S : Set E3) (f : E3 → E3 → ℝ) (d : E3 → Bool) (b : Bool) : Set E3 :=
  {y | y ∈ U ∧ y ∉ S ∧ tsLabel f d y = b}

include ho hf hd in
private theorem ts_region_open (b : Bool) : IsOpen (tsRegion U S f d b) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨hx, hx', hb⟩
  have h := hf x hx
  have hc : ContinuousAt (f x) x := (contMDiffAt_iff_contDiffAt.mp h.1).continuousAt
  have he : ∀ᶠ y in 𝓝 x, f x y ≠ 0 ∧ (0 < f x y ↔ 0 < f x x) := by
    rcases lt_or_gt_of_ne (h.2.2.self_of_nhds.not.mp hx') with hneg | hpos
    · filter_upwards [hc.eventually (gt_mem_nhds hneg)] with y hy
      exact ⟨ne_of_lt hy, iff_of_false (not_lt.mpr (le_of_lt hy)) (not_lt.mpr hneg.le)⟩
    · filter_upwards [hc.eventually (lt_mem_nhds hpos)] with y hy
      exact ⟨ne_of_gt hy, iff_of_true hy hpos⟩
  filter_upwards [ho.mem_nhds hx, h.2.2, he, ts_label_local hd hx] with y hy hy' hf' he'
  have hn := hy'.not.mpr hf'.1
  refine ⟨hy, hn, (he' hn).trans ?_⟩
  simp only [hf'.2]
  exact hb

include ho hf hd in
private theorem ts_region_closure (hx : x ∈ S) (hxU : x ∈ U) (b : Bool) :
    x ∈ closure (tsRegion U S f d b) := by
  have h := hf x hxU
  have hz : f x x = 0 := h.2.2.self_of_nhds.mp hx
  have hn : fderiv ℝ (f x) x ≠ 0 := by
    intro he
    apply h.2.1
    rw [mfderiv_eq_fderiv]
    ext v
    exact DFunLike.congr_fun he v
  by_contra hv
  have ht : ∀ᶠ y in 𝓝 x, f x y ≠ 0 → (d x ^^ decide (0 < f x y)) ≠ b := by
    filter_upwards [ho.mem_nhds hxU, h.2.2, ts_label_local hd hxU,
      isClosed_closure.isOpen_compl.mem_nhds hv] with y hy hsy hd' hv' hne he
    have hs := hsy.not.mpr hne
    exact hv' (subset_closure ⟨hy, hs, (hd' hs).trans he⟩)
  apply hn
  by_cases hb : (d x ^^ true) = b
  · have hm : IsLocalMax (f x) x := by
      filter_upwards [ht] with y hy
      rw [hz]
      exact le_of_not_gt fun hpos => hy (ne_of_gt hpos) (by simpa [hpos] using hb)
    exact hm.fderiv_eq_zero
  · have hb' : (d x ^^ false) = b := by
      exact (show ∀ a b : Bool, (a ^^ true) ≠ b → (a ^^ false) = b by decide) _ _ hb
    have hm : IsLocalMin (f x) x := by
      filter_upwards [ht] with y hy
      rw [hz]
      exact le_of_not_gt fun hneg => hy (ne_of_lt hneg) (by simpa [not_lt.mpr hneg.le] using hb')
    exact hm.fderiv_eq_zero

/-- Two open sides of the embedded surface, with common frontier relative to U. -/
theorem ts_sides (ho : IsOpen U) (hp : proper_in S U)
    (hf : ∀ x ∈ U, defines_surface_at 2 (f x) S x)
    (hd : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, (d y ^^ tsFlip S (f y) (f x) y) = d x) :
    ∃ V W : Set E3, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧ V ∪ W = U \ S ∧
      closure V ∩ closure W ∩ U = S := by
  let V := tsRegion U S f d false
  let W := tsRegion U S f d true
  have hv := ts_region_open ho hf hd false
  have hw := ts_region_open ho hf hd true
  have hdj : Disjoint V W := Set.disjoint_left.mpr fun _ h h' =>
    Bool.false_ne_true (h.2.2.symm.trans h'.2.2)
  have he : V ∪ W = U \ S := by
    ext x
    constructor
    · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
    · rintro ⟨h, h'⟩
      cases he : tsLabel f d x
      · exact Or.inl ⟨h,h',he⟩
      · exact Or.inr ⟨h,h',he⟩
  refine ⟨V,W,hv,hw,hdj,he,Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨⟨hx, hx'⟩, hu⟩
    by_contra hs
    rcases (show x ∈ V ∪ W from he.symm ▸ ⟨hu, hs⟩) with h | h
    · exact Set.disjoint_left.mp (hdj.closure_right hv) h hx'
    · exact Set.disjoint_left.mp (hdj.closure_left hw) hx h
  · intro x hx
    have hc := ts_region_closure ho hf hd hx (hp.1 hx)
    exact ⟨⟨hc false, hc true⟩, hp.1 hx⟩

end RemovableSingularityLean.LocalGeometry
