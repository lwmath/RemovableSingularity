/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxParams
import Mathlib.Tactic.Positivity

/-!
# Coverage outside the closed cores

§5. A point outside the cores in the
working region has a minimizing center with a contributing fan.
Its parameter lies strictly beyond that center's core even at a tie.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open Metric

/-- The part of the surface outside all closed intrinsic cores. -/
@[expose] def fluxOmega (S P : Set E3) (d k : ℝ) : Set E3 :=
  {x ∈ S | ∀ p ∈ P, E (k * R S d p / 20) < D S p x}

/-- Centers realizing a minimum somewhere with the required comparison margin. -/
@[expose] def fluxContributing (S P V : Set E3) (d k : ℝ) : Set E3 :=
  {p ∈ P | ∃ x ∈ S, closedBall x (13/4*d) ⊆ V ∧
    fluxEnvelope S P d k x = fluxCost S d k p x}

theorem flux_cover {S P V : Set E3} {d k : ℝ} {A : E3 → Q → E3 × E3}
    (hP : P.Finite) (hd : 0 < d) (hk : 0 < k)
    (hb : ∀ x ∈ S ∩ V, fluxEnvelope S P d k x < ⊤ ∧ fluxRadius S P d k x < 2*d)
    (ha : ∀ p ∈ fluxContributing S P V d k, ∀ y, y ≠ p →
      fluxEnvelope S P d k y = fluxCost S d k p y → fluxEnvelope S P d k y < ⊤ →
      fluxRadius S P d k y < 2*d →
      ∃ T ∈ Ioo 0 (2*d), ∃ φ ∈ Ioc (-π) π, (A p (T,φ)).1 = y ∧ D S p y = E T)
    {x : E3} (hx : x ∈ fluxOmega S P d k) (hm : closedBall x (13/4*d) ⊆ V) :
    x ∈ ⋃ p ∈ fluxContributing S P V d k,
      (fun q => (A p q).1) '' fluxParams S P d k p (A p) := by
  obtain ⟨hfin,hr⟩ := hb x ⟨hx.1,hm (mem_closedBall_self (by positivity))⟩
  obtain ⟨p,hp,_,he⟩ := flux_realize hP hfin
  have hc : p ∈ fluxContributing S P V d k := ⟨hp,x,hx.1,hm,he⟩
  have hlt := hx.2 p hp
  have hn : x ≠ p := by
    rintro rfl
    rw [intrinsicEDist_self hx.1] at hlt
    exact (not_lt_of_ge bot_le) hlt
  obtain ⟨T,hT,θ,hθ,hy,hD⟩ := ha p hc x hn he hfin hr
  rw [hD] at hlt
  refine mem_iUnion₂.mpr ⟨p,hc,(T,θ),⟨⟨⟨lt_of_not_ge (fun h => hlt.not_ge (ENNReal.ofReal_le_ofReal h)),hT.2⟩,hθ⟩,?_⟩,hy⟩
  have hnon : 0 ≤ k * R S d p / 20 :=
    div_nonneg (mul_nonneg hk.le ENNReal.toReal_nonneg) (by norm_num)
  change fluxRadius S P d k (A p (T,θ)).1 = k * R S d p / 20 + T
  rw [hy,fluxRadius,he,fluxCost,hD,← ENNReal.ofReal_add hnon hT.1.le,
    ENNReal.toReal_ofReal (add_nonneg hnon hT.1.le)]

end RemovableSingularityLean.IntrinsicFlux
