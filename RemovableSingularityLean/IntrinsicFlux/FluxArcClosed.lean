/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcDistance

/-!
# Closed subarcs of the oriented levels

§5. The endpoints have the same polar time as the
open arc, so the entire closed arc lies in the surface. The distance
estimate applies up to both endpoints.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


theorem flux_arc_closed {K : Set E3} {H : ℝ} (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (r : ℝ) (i : ↥(fluxContributing S P V d k) × ℕ) (hl : 0 < L i r) :
    let γ := fun t => g i (r,t)
    (∀ t ∈ Icc 0 (L i r), γ t ∈ S) ∧ LipschitzOnWith 1 γ (Icc 0 (L i r)) ∧
    ∀ t ∈ Ioo 0 (L i r), ∃ v, HasDerivAt γ v t ∧ ‖v‖ = 1 := by
  intro γ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨_,_,δ,hδ,_,_,_,hA,_⟩ := (hfan i.1 i.1.property).1
  obtain ⟨_,hc,hd⟩ := ((ha.2 i.1).2 r).2.2.1 i.2
  obtain ⟨_,_,_,_,ht,_,h₀,h₁⟩ := hc hl
  have hm (θ : ℝ) : (A i.1 (r-k*cappedRadius S d i.1/20,θ)).1 ∈ S :=
    (hA _ ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩ θ).1.1
  refine ⟨?_,?_,?_⟩
  · intro t h
    rcases h.1.eq_or_lt with he|hu
    · rw [← he]
      exact (congrArg (· ∈ S) h₀).mpr (hm _)
    rcases h.2.eq_or_lt with he|hv
    · rw [he]
      exact (congrArg (· ∈ S) h₁).mpr (hm _)
    exact (hd t ⟨hu,hv⟩).2.2.1.1
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    rcases le_total x y with h|h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact flux_arc_distance ha r i x y hx.1 h hy.2
    rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact flux_arc_distance ha r i y x hy.1 h hx.2
  intro t h
  obtain ⟨_,_,_,_,_,hv,hn⟩ := hd t h
  exact ⟨_,hv,hn⟩

end RemovableSingularityLean.IntrinsicFlux
