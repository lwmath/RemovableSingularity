/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TSTransitionBase
import RemovableSingularityLean.LocalGeometry.TSSign
import Mathlib.Tactic.NormNum

/-!
# Local constancy across the surface

§2. A change of local defining equation gives a single
transition bit on an ambient neighborhood, even where the positive
and negative sides come together. On the surface the bit follows
the gradients. On either side it follows the signs of the equations.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace Manifold

variable {S : Set E3} {x : E3} {f g h : E3 → ℝ}

private theorem ts_sign_off (hx : x ∉ S) (hf : defines_surface_at 2 f S x) :
    ∀ᶠ y in 𝓝 x, y ∉ S ∧ (0 < f y ↔ 0 < f x) := by
  have hc : ContinuousAt f x := (contMDiffAt_iff_contDiffAt.mp hf.1).continuousAt
  have hne := hf.2.2.self_of_nhds.not.mp hx
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [hf.2.2, hc.eventually (gt_mem_nhds h)] with y hy hy'
    exact ⟨hy.not.mpr (ne_of_lt hy'), iff_of_false (not_lt.mpr (le_of_lt hy')) (not_lt.mpr h.le)⟩
  · filter_upwards [hf.2.2, hc.eventually (lt_mem_nhds h)] with y hy hy'
    exact ⟨hy.not.mpr (ne_of_gt hy'), iff_of_true hy' h⟩

private theorem ts_flip_on (hx : x ∈ S) (hf : defines_surface_at 2 f S x)
    (hg : defines_surface_at 2 g S x) :
    ∀ᶠ y in 𝓝 x, y ∈ S → tsFlip S f g y = tsFlip S f g x := by
  have hnf := (gap_local_normal_eventually hf).self_of_nhds.1.continuousAt
  have hng := (gap_local_normal_eventually hg).self_of_nhds.1.continuousAt
  have hdiff : gapLocalNormal g x ≠ -gapLocalNormal g x := by
    intro h
    have hi := congrArg (inner ℝ (gapLocalNormal g x)) h
    rw [inner_neg_right, real_inner_self_eq_norm_sq,
      (gap_local_normal_eventually hg).self_of_nhds.2.1] at hi
    norm_num at hi
  have he := ts_flip_normal hx hf hg
  cases hb : tsFlip S f g x
  · have he' : gapLocalNormal f x = gapLocalNormal g x := by simpa [hb] using he
    have hne : gapLocalNormal f x ≠ -gapLocalNormal g x :=
      fun h => hdiff (he'.symm.trans h)
    filter_upwards [gap_local_normal_eventually hf, gap_local_normal_eventually hg,
      (hnf.sub hng.neg).eventually_ne (sub_ne_zero.mpr hne)] with y hfy hgy hy hs
    have h := ts_flip_normal hs hfy.2.2.1 hgy.2.2.1
    cases ht : tsFlip S f g y
    · rfl
    · exact (sub_ne_zero.mp hy (by simpa [ht] using h)).elim
  · have he' : gapLocalNormal f x = -gapLocalNormal g x := by simpa [hb] using he
    have hne : gapLocalNormal f x ≠ gapLocalNormal g x :=
      fun h => hdiff (h.symm.trans he')
    filter_upwards [(hnf.sub hng).eventually_ne (sub_ne_zero.mpr hne)] with y hy hs
    have hn' : gapLocalNormal f y ≠ gapLocalNormal g y := sub_ne_zero.mp hy
    simp [tsFlip, hs, hn']

/-- The transition bit is locally constant in the ambient space. -/
theorem ts_flip_local (hf : defines_surface_at 2 f S x) (hg : defines_surface_at 2 g S x) :
    ∀ᶠ y in 𝓝 x, tsFlip S f g y = tsFlip S f g x := by
  by_cases hx : x ∈ S
  · have he := ts_flip_normal hx hf hg
    cases hb : tsFlip S f g x
    · have h : gapLocalNormal f x = gapLocalNormal g x := by simpa [hb] using he
      filter_upwards [ts_flip_on hx hf hg, ts_same_side hx hf hg h] with y hy hs
      by_cases hy' : y ∈ S
      · exact (hy hy').trans hb
      · simp [tsFlip, hy', hs]
    · have h : gapLocalNormal f x = -gapLocalNormal g x := by simpa [hb] using he
      filter_upwards [ts_flip_on hx hf hg, ts_opp_side hx hf hg h, hg.2.2] with y hy hs hz
      by_cases hy' : y ∈ S
      · exact (hy hy').trans hb
      · rcases lt_or_gt_of_ne (hz.not.mp hy') with hneg | hpos
        · simp [tsFlip, hy', hs.mpr hneg, not_lt.mpr hneg.le]
        · simp [tsFlip, hy', hs, hpos, not_lt.mpr hpos.le]
  · filter_upwards [ts_sign_off hx hf, ts_sign_off hx hg] with y hy hy'
    simp only [tsFlip, hx, hy.1, ↓reduceIte, hy.2, hy'.2]

end RemovableSingularityLean.LocalGeometry
