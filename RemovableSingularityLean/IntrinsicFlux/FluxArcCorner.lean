/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcMatching
public import RemovableSingularityLean.IntrinsicFlux.FluxArcRecover
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelFiber

/-!
# Arrival and departure at every buffered corner

§5. Recover the two endpoints from the opposite
signs on the terminal fiber. The same argument applies when both
labels lie in a single fan.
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

theorem flux_arc_corner {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    ∀ᵐ r : ℝ, ∀ x ∈ fluxLevelCorners S V s d r,
      (∃ i : ↥Z × ℕ, 0 < L i r ∧ g i (r,0) = x) ∧
      (∃ j : ↥Z × ℕ, 0 < L j r ∧ g j (r,L j r) = x) := by
  intro Z s
  let τ := fun p => fluxClosedStop (T p)
  let l := fun p => k * cappedRadius S d p / 20
  let y := fun p θ => (A p (τ p θ,θ)).1
  have he := flux_arc_recover hs hproper ho hd hk hsel ha
  have hsg := flux_arc_sign hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha
  filter_upwards [flux_level_fiber hs hproper ho hd hk hsel] with r hr
  intro x hx
  obtain ⟨hn,hreg,p,q,θ,hθ,φ,hφ,hp,hq,hne,_⟩ := hr.2.2 x hx
  have hlabel (z : Z) (u : ℝ) (hu : u ∈ Ioc (-π) π) (hy : y z u = x) (start : Bool)
      (hsign : if start then 0 < ε z * deriv (τ z) u else ε z * deriv (τ z) u < 0) :
      ∃ i : ↥Z × ℕ, 0 < L i r ∧ (if start then g i (r,0) = x else g i (r,L i r) = x) := by
    obtain ⟨hi,hR,hL,hC,_⟩ := hreg z u hu hy
    have hu' : ε z * (ε z * u) = u := by rcases (ha.1.1 z).1 with h|h <;> simp [h]
    have h : FluxArcEnd S s (A z) (T z) (ε z) (l z) r start (ε z*u) x := by
      refine ⟨hL,hx.2.1,Or.inr ?_⟩
      rw [hu']
      exact ⟨hi,hR,hy.symm,hx.1,hn,hC,hsign⟩
    obtain ⟨n,hL',he'⟩ := he z r start _ _ h
    refine ⟨(z,n),hL',?_⟩
    cases start <;> exact he'.2
  obtain ⟨hi,_,_,_,hdθ⟩ := hreg p θ hθ hp
  have hj := (hreg q φ hφ hq).1
  have hv := hsg p q θ hi φ hj (hp.trans hq.symm) hne (by rw [← hp] at hn; exact hn) hdθ
  rcases (mul_neg_iff.mp hv) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨hlabel p θ hθ hp true h₁,hlabel q φ hφ hq false h₂⟩
  exact ⟨hlabel q φ hφ hq true h₂,hlabel p θ hθ hp false h₁⟩

end RemovableSingularityLean.IntrinsicFlux
