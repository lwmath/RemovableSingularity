/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxActive
public import RemovableSingularityLean.IntrinsicFlux.FluxDouble
import RemovableSingularityLean.IntrinsicFlux.FluxInterior
import Mathlib.Tactic.Linarith

/-!
# The actual direction field inside a shifted cell

§5. On the strict interior of a minimizing ray the
upper supports all have derivative one. The active support, and hence
the intrinsic incoming direction, is locally unique.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real
local notation "Q" => ℝ × ℝ

/-- Used on the single-direction locus. At ties the traces are taken separately. -/
@[expose] noncomputable def fluxDirection (S : Set E3) (s : E3 → ℝ) (x : E3) : E3 :=
  Classical.epsilon (fun v => v ∈ fluxIncoming S s x)

theorem flux_direction_eq {S : Set E3} {s : E3 → ℝ} {x v : E3}
    (h : fluxIncoming S s x = {v}) : fluxDirection S s x = v := by
  have he : ∃ w, w ∈ fluxIncoming S s x := ⟨v,h.symm ▸ mem_singleton v⟩
  have hm : fluxDirection S s x ∈ fluxIncoming S s x := Classical.epsilon_spec he
  rwa [h,mem_singleton_iff] at hm

theorem flux_unique {S P : Set E3} {x v : E3} {γ : ℝ → E3} {d k t : ℝ} {C : Set (E3 → ℝ)}
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k) (hPS : P ⊆ S)
    (hx : γ t = x) (hγ : HasDerivAt γ v t) (hv : ‖v‖ = 1)
    (hline : ∀ᶠ r in 𝓝 t, γ r ∈ S ∧ fluxRadius S P d k (γ r) = fluxRadius S P d k x + (r-t))
    (hC : C.Finite)
    (hu : ∀ u ∈ C, ∀ w ∈ C, u x = w x → gapBaseGradient S u x = gapBaseGradient S w x → u = w)
    (ha : ∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y)
    (hm : ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
      ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1 ∧ fluxRadius S P d k y ≤ u y) :
    let s := fluxRadius S P d k
    x ∉ fluxInterface S s ∧ fluxIncoming S s x = {v} ∧
      ∃ u ∈ C, ContDiffAt ℝ 2 u x ∧ gapBaseGradient S u x = v ∧
        ∀ᶠ y in 𝓝[S] x, s y = u y ∧ fluxIncoming S s y = {gapBaseGradient S u y} := by
  subst x
  intro s
  have hx := hline.self_of_nhds.1
  obtain ⟨u,huc,he,hl⟩ := flux_interior hs hγ hv hline hC hu hm
  have hh : ∀ᶠ y in 𝓝[S] (γ t), s y = u y ∧ fluxIncoming S s y = {gapBaseGradient S u y} := by
    filter_upwards [hl,flux_active hs hd hk hPS hC ha hm] with y hy hy'
    refine ⟨hy.1,Set.ext fun w => ?_⟩
    rw [hy' w,mem_singleton_iff]
    constructor
    · rintro ⟨f,hf,hval,rfl⟩
      rw [hy.2 _ hf hval]
    rintro rfl
    exact ⟨u,huc,hy.1,rfl⟩
  have hi := (hh.self_of_nhdsWithin hx).2.trans (congrArg (fun z => ({z} : Set E3)) he)
  refine ⟨fun h => h.2 ?_,hi,u,huc,((hm.self_of_nhdsWithin hx).2 u huc).1,he,hh⟩
  rw [hi]
  exact subsingleton_singleton

end RemovableSingularityLean.IntrinsicFlux
