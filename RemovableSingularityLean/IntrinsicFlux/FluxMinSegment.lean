/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowChart
import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import RemovableSingularityLean.OneSidedCurvature.MassMinimizer
import RemovableSingularityLean.OneSidedCurvature.MassFlowFan

/-!
# Smooth minimizing segments in a compactly contained intrinsic ball

For a singleton center the nearest-center cell is the intrinsic
ball itself. The minimizing segment agrees with one ray of its
geodesic fan, which is defined past both endpoints.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature

local notation "E" => ENNReal.ofReal

private theorem flux_segment_window {S : Set E3} (hs : embedded_surface S) :
    ∃ U, proper_in S U ∧ IsOpen U := by
  refine ⟨interior {x | x ∈ closure S → x ∈ S},⟨?_,?_⟩,isOpen_interior⟩
  · intro x hx
    obtain ⟨g,hg⟩ := hs x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [gap_local_normal_eventually hg] with y hy
    intro hyc
    have he := hy.2.2.1
    apply he.2.2.self_of_nhds.mpr
    by_contra hne
    obtain ⟨z,⟨hz,hz'⟩,hzs⟩ := mem_closure_iff_nhds.mp hyc _
      (he.2.2.and (he.1.continuousAt.eventually_ne hne))
    exact hz' (hz.mp hzs)
  exact fun _ h => interior_subset h.2 h.1

theorem flux_min_segment {S : Set E3} {p q : E3} {R t : ℝ} (hs : embedded_surface S)
    (hp : p ∈ S) (hq : q ∈ S) (ht : 0 ≤ t) (hlt : t < R)
    (he : intrinsicEDist S p q = E t)
    (hk : IsCompact (closure {y ∈ S | intrinsicEDist S p y < E R}))
    (hks : closure {y ∈ S | intrinsicEDist S p y < E R} ⊆ S) :
    ∃ γ V : ℝ → E3, γ 0 = p ∧ γ t = q ∧ ∀ s ∈ Icc 0 t,
      MassUnitAt S γ V s ∧ intrinsicEDist S p (γ s) = E s ∧ (∀ᶠ u in 𝓝 s, γ u ∈ S) := by
  obtain ⟨U,hpU,ho⟩ := flux_segment_window hs
  let K := closure {y ∈ S | intrinsicEDist S p y < E R}
  have hku : K ⊆ U := hks.trans hpU.1
  let rank := fun _ : E3 => (0 : ℕ)
  have hsub : ∀ w ∈ ({p} : Set E3), massCell S {p} rank (R/2) w ⊆ S ∩ K := by
    rintro w hw y hy
    obtain rfl := mem_singleton_iff.mp hw
    exact ⟨hy.1,subset_closure ⟨hy.1,by simpa only [mul_div_cancel₀ R two_ne_zero] using hy.2.1⟩⟩
  have hq' : q ∈ massCell S {p} rank (R/2) p := by
    refine ⟨hq,?_,?_⟩
    · rw [mul_div_cancel₀ R two_ne_zero,he]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr hlt
    intro w hw
    rw [mem_singleton_iff.mp hw]
    exact Or.inr ⟨le_rfl,le_rfl⟩
  obtain ⟨T,γ,hT,hT',h0,hend,hm,hl,hi,_⟩ := mass_cell_minimizer hs hpU ho hk hku
    (finite_singleton p) (mem_singleton p) hsub hq'
  have heq := hi 0 T le_rfl hT le_rfl
  rw [h0,hend,he,sub_zero] at heq
  obtain rfl := (ENNReal.ofReal_eq_ofReal_iff ht hT).mp heq
  obtain ⟨_,_,δ,F,hδ,_,_,_,hF,hstart,_,_,hfan⟩ := mass_cell_fan hs hpU ho hk hku
    (finite_singleton p) (mem_singleton p) hp hsub (half_pos (ht.trans_lt hlt))
  have hreach : ∃ θ, ∀ s ∈ Icc 0 t, γ s = (F (s,θ)).1 := by
    rcases ht.eq_or_lt with hzero | ht'
    · subst t
      refine ⟨0,fun s hs' => ?_⟩
      rw [le_antisymm hs'.2 hs'.1,h0,hstart]
    obtain ⟨θ,_,hmatch⟩ := hfan t ⟨ht',hT'⟩ γ h0 hm hl (by rwa [hend])
    exact ⟨θ,hmatch⟩
  obtain ⟨θ,hmatch⟩ := hreach
  refine ⟨fun s => (F (s,θ)).1,fun s => (F (s,θ)).2,
    (hmatch 0 (left_mem_Icc.mpr ht)).symm.trans h0,
    (hmatch t (right_mem_Icc.mpr ht)).symm.trans hend,?_⟩
  intro s h
  have hs' : s ∈ Ioo (-δ) (2 * (R/2)) := ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2.trans_lt hT'⟩
  refine ⟨(hF s hs' θ).1,?_,(isOpen_Ioo.eventually_mem hs').mono fun _ h' => (hF _ h' θ).1.1⟩
  simpa only [h0,sub_zero,hmatch s h] using hi 0 s le_rfl h.1 h.2

end RemovableSingularityLean.IntrinsicFlux
