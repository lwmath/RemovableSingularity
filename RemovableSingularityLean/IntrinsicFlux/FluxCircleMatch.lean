/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCircleSegment
public import RemovableSingularityLean.IntrinsicFlux.FluxCircleEnds
public import RemovableSingularityLean.IntrinsicFlux.FluxCircleCorner

/-!
# Circle comparison when passing a corner

§5. The predicted positions use the same remaining
time and the same normal at the junction. Their difference is
bounded by three times the shifted radius times the jump.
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

theorem flux_circle_match {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    let Y := fluxCirclePrediction S d k A ν ε a b g
    let J := fluxHitJump A T ε b c L g
    ∀ᵐ r : ℝ, ∀ i j, FluxArcNext L g r i j → ∀ τ,
      E ‖Y r j 0 τ - Y r i (L i r) τ‖ ≤ E (3*r) * J r i := by
  intro Y J
  filter_upwards [flux_circle_ends hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha]
    with r hr
  intro i j hij τ
  obtain ⟨hp,_,hi,_⟩ := flux_circle_arc hs hproper ho hd hd' hk hK hsel hν ha r i hij.1
  have hj := (flux_circle_arc hs hproper ho hd hd' hk hK hsel hν ha r j hij.2.1).2.1
  have hx := flux_arc_half hs hd' hK hν hsel ha r i hij.1 (L i r) (right_mem_Icc.mpr hij.1.le)
  have hn := ((hν _ hx).2.self_of_nhdsWithin hx.1).1
  unfold Y fluxCirclePrediction
  dsimp only
  rw [hi,hj,← hij.2.2]
  exact (flux_circle_corner hp τ _ _ _ _ hn).trans (mul_le_mul_right (hr i j hij) _)

end RemovableSingularityLean.IntrinsicFlux
