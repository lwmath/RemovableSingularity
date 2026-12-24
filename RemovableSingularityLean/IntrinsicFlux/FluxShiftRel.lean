/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcFinite
public import RemovableSingularityLean.IntrinsicFlux.FluxArcContinue
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalkMeasurable
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Displacements through the actual matched intervals

§5. Fix a common measurable set of regular levels
before choosing a displacement. Endpoints of the displacement
are in the interiors of arcs, with all intervening ends matched.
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

/-- Selected levels on which both directions of the matching are unique. -/
@[expose] def FluxShiftLevels {ι : Type} (L : ι → ℝ → ℝ) (g : ι → Q → E3)
    (B : Set ℝ) : Prop :=
  let R := FluxArcNext L g
  MeasurableSet B ∧ (∀ᵐ r : ℝ, r ∈ B) ∧ ∀ r ∈ B,
    {i | 0 < L i r}.Finite ∧
    (∀ i j k, R r i j → R r i k → j = k) ∧ (∀ i j k, R r i k → R r j k → i = j)

/-- Forward translation between open positions, through a finite list
of arcs. The same arc may appear arbitrarily many times. -/
@[expose] def FluxShiftRel {ι : Type} (L : ι → ℝ → ℝ) (g : ι → Q → E3)
    (B : Set ℝ) (t : ℝ) (x y : E3) : Prop :=
  0 ≤ t ∧ ∃ r ∈ B, ∃ p i j u v,
    FluxShiftWalk (fun k => L k r) (FluxArcNext L g r) t p i j u v ∧
      g i (r,u) = x ∧ g j (r,v) = y

theorem flux_shift_levels {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    let s := fluxRadius S P d k
    let R := FluxArcNext L g
    ∃ B, FluxShiftLevels L g B ∧ ∀ r ∈ B, ∀ i, 0 < L i r →
      ((g i (r,L i r) ∈ fluxInterface S s → closedBall (g i (r,L i r)) (13/4*d) ⊆ V) →
        ∃! j, R r i j) ∧
      ((g i (r,0) ∈ fluxInterface S s → closedBall (g i (r,0)) (13/4*d) ⊆ V) →
        ∃! j, R r j i) := by
  intro s R
  let M := fun r => {i | 0 < L i r}
  let D := {r | (M r).Finite ∧
    ((∀ i j k, R r i j → R r i k → j = k) ∧ (∀ i j k, R r i k → R r j k → i = j)) ∧
      ∀ i ∈ M r,
        ((g i (r,L i r) ∈ fluxInterface S s → closedBall (g i (r,L i r)) (13/4*d) ⊆ V) →
          ∃! j, R r i j) ∧
        ((g i (r,0) ∈ fluxInterface S s → closedBall (g i (r,0)) (13/4*d) ⊆ V) →
          ∃! j, R r j i)}
  have hD : ∀ᵐ r : ℝ, r ∈ D := by
    filter_upwards [flux_arc_finite hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha,
      (flux_arc_matching hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha).2,
      flux_arc_continue hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha] with r hf hm hc
    exact ⟨hf,hm.2.2,hc⟩
  let B := (toMeasurable volume Dᶜ)ᶜ
  have hb : ∀ᵐ r : ℝ, r ∈ B := by
    rw [ae_iff]
    change volume Bᶜ = 0
    rw [show Bᶜ = toMeasurable volume Dᶜ from compl_compl _,measure_toMeasurable]
    exact ae_iff.mp hD
  have hi : B ⊆ D := fun x hx => Classical.byContradiction fun h => hx (subset_toMeasurable volume Dᶜ h)
  exact ⟨B,⟨(measurableSet_toMeasurable _ _).compl,hb,
    fun _ h => ⟨(hi h).1,(hi h).2.1⟩⟩,fun _ h => (hi h).2.2⟩

end RemovableSingularityLean.IntrinsicFlux
