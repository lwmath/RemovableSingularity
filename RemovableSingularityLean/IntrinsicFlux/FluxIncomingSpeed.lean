/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxActive
import RemovableSingularityLean.IntrinsicFlux.FluxGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Incoming velocities along a differentiable arc

Each incoming velocity is the tangential gradient of an active branch.
Along the arc this branch touches the radius from above, so their
derivatives agree whenever the restricted radius is differentiable.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

theorem flux_incoming_speed {S P : Set E3} {d k : ℝ} {x v : E3} {γ : ℝ → E3}
    {C : Set (E3 → ℝ)} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k) (hPS : P ⊆ S)
    (hC : C.Finite) (ha : ∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y)
    (hm : ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
      ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1 ∧ fluxRadius S P d k y ≤ u y)
    (hv : v ∈ fluxIncoming S (fluxRadius S P d k) x) (h0 : γ 0 = x)
    (hg : DifferentiableAt ℝ γ 0) (hr : DifferentiableAt ℝ (fluxRadius S P d k ∘ γ) 0)
    (hγ : ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ S) :
    MassTangent S x v ∧ ‖v‖ = 1 ∧ ⟪v,deriv γ 0⟫ = deriv (fluxRadius S P d k ∘ γ) 0 := by
  subst x
  have hx := hγ.self_of_nhds
  obtain ⟨u,hu,he,hv'⟩ :=
    ((flux_active hs hd hk hPS hC ha hm).self_of_nhdsWithin hx v).mp hv
  obtain ⟨β,V,hβ,rfl,hgeo,_⟩ := hv
  obtain ⟨_,hnorm,hder,_⟩ := hgeo.self_of_nhds
  refine ⟨⟨β,0,hβ,hder,hgeo.mono fun _ h => h.1⟩,hnorm,?_⟩
  have ht : Tendsto γ (𝓝 0) (𝓝[S] (γ 0)) := tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt,hγ⟩
  have hmin : IsLocalMin (fun t => u (γ t) - fluxRadius S P d k (γ t)) 0 := by
    filter_upwards [ht.eventually hm] with t h
    change u (γ 0) - fluxRadius S P d k (γ 0) ≤ u (γ t) - fluxRadius S P d k (γ t)
    rw [he, sub_self]
    exact sub_nonneg.mpr (h.2 u hu).2.2
  have hdif := ((hm.self_of_nhdsWithin hx).2 u hu).1.differentiableAt (by decide)
  have heq := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero
    ((hdif.hasFDerivAt.comp_hasDerivAt 0 hg.hasDerivAt).sub hr.hasDerivAt))
  have htan := flux_tangent hs (x := γ 0) (v := deriv γ 0) ⟨γ,0,rfl,hg.hasDerivAt,hγ⟩
  obtain ⟨g,hg'⟩ := hs _ hx
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg').self_of_nhds
  rw [gap_tangentConeAt_eq hx hg' hn (fun z => (ho z).mp), SetLike.mem_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_right] at htan
  rw [← hv', higher_gradient_local hs hx hg' hdif, inner_sub_left, real_inner_smul_left,
    htan, mul_zero, sub_zero, inner_gradient_left, heq]

end RemovableSingularityLean.IntrinsicFlux
