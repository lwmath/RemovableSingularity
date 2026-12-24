/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHitWeightEq
public import RemovableSingularityLean.IntrinsicFlux.FluxHitScaled
public import RemovableSingularityLean.IntrinsicFlux.FluxHitVariation
import Mathlib.Tactic.Positivity

/-!
# Subtracting the gradient error on the actual level arcs

§5. Bound the test at the starting point by its
value at each hit plus the same gradient integral. A single
gradient error suffices for all hits together.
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

theorem flux_hit_remainder {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    {f : E3 → ℝ} (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r)
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let s := fluxRadius S P d k
    let J := fluxHitJump A T ε b c L g
    let w := fluxHitWeight S V s f d L g
    let C := fun r => fluxShiftCost (fun j => L j r) (FluxArcNext L g r) (2*π*r)
    ∀ᵐ r : ℝ, ∀ i x, x ∈ Ioo 0 (L i r) →
      let X := g i (r,x)
      ∀ D₀, fluxShiftIntegral (FluxShiftRel L g B) s
          (fun u => E ‖gapBaseGradient S f u‖) X ≤ D₀ →
        (E |f X| * min 1 (C r (J r) i x) / E (s X))^2 - 2 * (D₀ / E (s X))^2 ≤
          2 * (C r (w r) i x / E r) := by
  intro s J w C
  have he := flux_hit_weight_eq hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha hf
  filter_upwards [he,hb.1.2.1] with r hr hB
  intro i x hx X D₀ hD
  have hrad : s X = r := ((((ha.2 i.1).2 r).2.2.1 i.2).2.2 x hx).2.2.2.1
  have hr' : 0 < r := by
    have ht := ((((ha.2 i.1).2 r).2.2.1 i.2).2.1 (hx.1.trans hx.2)).2.2.2.2.1.1
    have hp := cappedRadius_pos hs hd (hsel.2.1 i.1.property.1).1
    exact lt_trans (by positivity) (sub_pos.mp ht)
  rw [hrad]
  refine flux_hit_scaled (y := fun j => E |f (g j (r,L j r))|)
    (ENNReal.ofReal_ne_zero_iff.mpr hr') ENNReal.ofReal_ne_top ?_ hr
  intro j p hp
  exact (flux_hit_variation hsel ha hb hbound hB hp).trans (add_le_add le_rfl hD)

end RemovableSingularityLean.IntrinsicFlux
