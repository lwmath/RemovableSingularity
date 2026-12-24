/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxVertex
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two active profiles near a nonvertex interface point

§5. Exclude every inactive branch in a common neighborhood.
The two remaining gradients stay distinct by continuity, so the tie
set there is exactly their equal-value locus.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "G" => gapBaseGradient

variable {S : Set E3} {s : E3 → ℝ} {x : E3} {C : Set (E3 → ℝ)}

/-- Points with more than one intrinsic incoming direction. -/
@[expose] def fluxInterface (S : Set E3) (s : E3 → ℝ) : Set E3 :=
  {x ∈ S | ¬ (fluxIncoming S s x).Subsingleton}

theorem flux_gradient_continuous {u : E3 → ℝ} (hs : embedded_surface S)
    (hx : x ∈ S) (hu : ContDiffAt ℝ 2 u x) : ContinuousWithinAt (G S u) S x := by
  obtain ⟨f,hf⟩ := hs x hx
  have hg : ContinuousWithinAt (gradient u) S x :=
    ((InnerProductSpace.toDual ℝ E3).symm.continuous.continuousAt.comp
      (hu.continuousAt_fderiv (by decide))).continuousWithinAt
  have hn : ContinuousWithinAt (gapLocalNormal f) S x :=
    (gap_local_normal_eventually hf).self_of_nhds.1.continuousAt.continuousWithinAt
  refine (hg.sub ((hn.inner (𝕜 := ℝ) hg).smul hn)).congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gap_local_normal_eventually hf),
    nhdsWithin_le_nhds (hu.eventually (by simp))] with y hy hfy hu'
  exact higher_gradient_local hs hy hfy.2.2.1 (hu'.differentiableAt (by decide))

theorem flux_double (hs : embedded_surface S) (hx : x ∈ S) (hC : C.Finite)
    (hu : ∀ u ∈ C, ∀ v ∈ C, u x = v x → G S u x = G S v x → u = v)
    (hm : ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, s y = u y) ∧
      ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖G S u y‖ = 1 ∧ s y ≤ u y)
    (ha : ∀ᶠ y in 𝓝[S] x, ∀ v, v ∈ fluxIncoming S s y ↔
      ∃ u ∈ C, s y = u y ∧ G S u y = v)
    (hi : x ∈ fluxInterface S s) (hn : ¬ fluxVertex S s x) :
    ∃ u ∈ C, ∃ v ∈ C, s x = u x ∧ s x = v x ∧ G S u x ≠ G S v x ∧
      ∀ᶠ y in 𝓝[S] x, s y = min (u y) (v y) ∧ G S u y ≠ G S v y ∧
        (y ∈ fluxInterface S s ↔ u y = v y) := by
  obtain ⟨a,h₁,b,h₂,hab⟩ := Set.not_subsingleton_iff.mp hi.2
  obtain ⟨u,huc,he,rfl⟩ := (ha.self_of_nhdsWithin hx a).mp h₁
  obtain ⟨v,hvc,he',rfl⟩ := (ha.self_of_nhdsWithin hx b).mp h₂
  have hc := (hm.self_of_nhdsWithin hx).2
  have ht : ∀ᶠ y in 𝓝[S] x, ∀ w ∈ C, s y = w y → w = u ∨ w = v := by
    refine (eventually_all_finite hC).mpr fun w hw => ?_
    rcases (hc w hw).2.2.eq_or_lt with h|h
    · have h₃ := (ha.self_of_nhdsWithin hx _).mpr ⟨w,hw,h,rfl⟩
      refine Eventually.of_forall fun _ _ => ?_
      by_contra! hne
      exact hn ⟨_,h₁,_,h₂,_,h₃,hab,
        fun heq => hne.1 (hu w hw u huc (h.symm.trans he) heq.symm),
        fun heq => hne.2 (hu w hw v hvc (h.symm.trans he') heq.symm)⟩
    rw [he] at h
    have hh := ((hc u huc).1.continuousAt.eventually_lt
      (hc w hw).1.continuousAt h)
    filter_upwards [hm,nhdsWithin_le_nhds hh] with y hmy hlt hwy
    exact (hlt.not_ge (hwy.symm.trans_le (hmy.2 u huc).2.2)).elim
  have hd := (flux_gradient_continuous hs hx (hc u huc).1).sub
    (flux_gradient_continuous hs hx (hc v hvc).1)
  refine ⟨u,huc,v,hvc,he,he',hab,?_⟩
  filter_upwards [self_mem_nhdsWithin,hm,ha,ht,hd.eventually_ne (sub_ne_zero.mpr hab)]
    with y hy hm' ha' ht' hne
  have hne' : G S u y ≠ G S v y := sub_ne_zero.mp hne
  have heq : s y = min (u y) (v y) := by
    refine le_antisymm (le_min (hm'.2 u huc).2.2 (hm'.2 v hvc).2.2) ?_
    obtain ⟨w,hw,h⟩ := hm'.1
    rcases ht' w hw h with rfl|rfl
    · exact (min_le_left _ _).trans_eq h.symm
    · exact (min_le_right _ _).trans_eq h.symm
  refine ⟨heq,hne',?_,?_⟩
  · intro h
    by_contra he''
    apply h.2
    intro a ha b hb
    obtain ⟨f,hf,hf',rfl⟩ := (ha' a).mp ha
    obtain ⟨g,hg,hg',rfl⟩ := (ha' b).mp hb
    rcases ht' f hf hf' with rfl|rfl <;> rcases ht' g hg hg' with rfl|rfl
    · rfl
    · exact (he'' (hf'.symm.trans hg')).elim
    · exact (he'' (hg'.symm.trans hf')).elim
    · rfl
  · intro h
    rw [h,min_self] at heq
    exact ⟨hy,fun hsub => hne' (hsub ((ha' _).mpr ⟨u,huc,heq.trans h.symm,rfl⟩)
      ((ha' _).mpr ⟨v,hvc,heq,rfl⟩))⟩

end RemovableSingularityLean.IntrinsicFlux
