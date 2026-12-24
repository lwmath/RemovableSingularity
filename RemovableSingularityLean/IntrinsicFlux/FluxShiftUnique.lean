/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftRel

/-!
# A partial bijection on the exterior

§5. The open positions determine their own arc,
level and time coordinate. The sequence of traversed arcs is then
unique in either direction, including for repeated circuits.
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

theorem flux_shift_points (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} {t : ℝ} {x y : E3} (h : FluxShiftRel L g B t x y) :
    let s := fluxRadius S P d k
    x ∈ fluxOmega S P d k ∧ y ∈ fluxOmega S P d k ∧
    s x ∈ B ∧ s x = s y ∧ x ∉ fluxInterface S s ∧ y ∉ fluxInterface S s := by
  intro s
  obtain ⟨_,r,hr,p,i,j,u,v,hp,rfl,rfl⟩ := h
  obtain ⟨_,_,hx,hx',hn,_⟩ := (((ha.2 i.1).2 r).2.2.1 i.2).2.2 u hp.2.2.2.2.1
  obtain ⟨_,_,hy,hy',hm,_⟩ := (((ha.2 j.1).2 r).2.2.1 j.2).2.2 v hp.2.2.2.2.2.1
  exact ⟨hx,hy,Eq.mpr (congrArg (· ∈ B) hx') hr,hx'.trans hy'.symm,hn,hm⟩

theorem flux_shift_unique (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftLevels L g B) (t : ℝ) :
    let F := FluxShiftRel L g B t
    (∀ x y z, F x y → F x z → y = z) ∧ (∀ x y z, F x z → F y z → x = y) := by
  intro F
  constructor
  · rintro x y z ⟨_,r,hr,p,i,j,u,v,hp,hx,rfl⟩ ⟨_,s,_,q,i',j',u',v',hq,hx',rfl⟩
    obtain ⟨rfl,h⟩ := flux_open_injective (u := (r,u)) (v := (s,u')) ha
      hp.2.2.2.2.1 hq.2.2.2.2.1 (hx.trans hx'.symm)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨_,rfl,rfl⟩ := flux_shift_walk_forward (hb.2.2 r hr).2.1 hp hq
    rfl
  rintro x y z ⟨_,r,hr,p,i,j,u,v,hp,rfl,hz⟩ ⟨_,s,_,q,i',j',u',v',hq,rfl,hz'⟩
  obtain ⟨rfl,h⟩ := flux_open_injective (u := (r,v)) (v := (s,v')) ha
    hp.2.2.2.2.2.1 hq.2.2.2.2.2.1 (hz.trans hz'.symm)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  obtain ⟨_,rfl,rfl⟩ := flux_shift_walk_backward (hb.2.2 r hr).2.2 hp hq
  rfl

end RemovableSingularityLean.IntrinsicFlux
