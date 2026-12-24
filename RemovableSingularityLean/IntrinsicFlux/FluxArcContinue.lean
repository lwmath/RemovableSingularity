/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcCorner

/-!
# Continuation at buffered ends and at seams

§5. Each buffered end has a unique successor or predecessor.
No buffer is needed to continue across a strict seam.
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

theorem flux_arc_continue {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let R := FluxArcNext L g
    ∀ᵐ r : ℝ, ∀ i : ↥Z × ℕ, 0 < L i r →
      ((g i (r,L i r) ∈ fluxInterface S s → closedBall (g i (r,L i r)) (13/4*d) ⊆ V) →
        ∃! j, R r i j) ∧
      ((g i (r,0) ∈ fluxInterface S s → closedBall (g i (r,0)) (13/4*d) ⊆ V) →
        ∃! j, R r j i) := by
  intro Z s R
  let l := fun p => k * cappedRadius S d p / 20
  have hh := flux_arc_corner hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha
  have hm := (flux_arc_matching hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha).2
  have hre := flux_arc_recover hs hproper ho hd hk hsel ha
  filter_upwards [hh,hm,flux_arc_classify hs hproper ho hd hk hsel ha] with r hr hmatch hcl
  intro i hi
  have hboth (start : Bool) (u : ℝ) (x : E3)
      (hx : FluxArcEnd S s (A i.1) (T i.1) (ε i.1) (l i.1) r start u x)
      (hb : x ∈ fluxInterface S s → closedBall x (13/4*d) ⊆ V) :
      (∃ j, 0 < L j r ∧ g j (r,0) = x) ∧ (∃ j, 0 < L j r ∧ g j (r,L j r) = x) := by
    rcases hx with ⟨hl,he,⟨_,ht,hp,hn⟩|⟨_,_,_,hm,_⟩⟩
    · obtain ⟨n,hL,h₀⟩ := hre i.1 r true (-π) x
        ⟨hl,he,Or.inl ⟨rfl,ht,hp,hn⟩⟩
      obtain ⟨m,hM,h₁⟩ := hre i.1 r false π x
        ⟨hl,he,Or.inl ⟨rfl,ht,hp,hn⟩⟩
      exact ⟨⟨(i.1,n),hL,h₀.2⟩,⟨(i.1,m),hM,h₁.2⟩⟩
    exact hr x ⟨hm,he,hb hm⟩
  constructor
  · intro hb
    obtain ⟨j,hj,hx⟩ := (hboth false _ _ (hcl i hi).2 hb).1
    have hij : R r i j := ⟨hi,hj,hx.symm⟩
    exact ⟨j,hij,fun k h => hmatch.2.2.1 i k j h hij⟩
  intro hb
  obtain ⟨j,hj,hx⟩ := (hboth true _ _ (hcl i hi).1 hb).2
  have hji : R r j i := ⟨hj,hi,hx⟩
  exact ⟨j,hji,fun k h => hmatch.2.2.2 k j i h hji⟩

end RemovableSingularityLean.IntrinsicFlux
