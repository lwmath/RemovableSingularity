/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHitLevel
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity

/-!
# Integrated length estimate for all crossings in one turn

§5. One inverse radius is already in the jump weight.
The other cancels against the length of one turn. The bound is
in the arclength coordinates of the area disintegration.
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

theorem flux_hit_turn {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (hb : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let R := FluxArcNext L g
    let w := fluxHitWeight S V s f d L g
    let B := fun r => ∑' i : ↥Z × ℕ, ∫⁻ x in Ioo 0 (L i r),
      fluxShiftCost (fun j => L j r) (R r) (2*π*r) (w r) i x
    (∫⁻ r, B r / E r) ≤ E (2*π) * fluxTraceSum Z A T (fun x => f x ^ 2 / s x) := by
  intro Z s R w B
  have hh := flux_hit_level hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha f
  obtain ⟨_,hJ,_⟩ := flux_crossing_bound hs hproper ho hd hk hsel hf hb
  refine le_trans ?_ (mul_le_mul_right hJ (E (2*π)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hh] with r hr
  have h : B r ≤ E (2*π*r) * fluxCrossingMass S V s f d r := hr _
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*π)] at h
  by_cases hz : E r = 0
  · rw [hz,mul_zero,zero_mul] at h
    rw [nonpos_iff_eq_zero.mp h,ENNReal.zero_div]
    exact bot_le
  rw [ENNReal.div_le_iff hz ENNReal.ofReal_ne_top]
  exact h.trans_eq (mul_right_comm _ _ _)

end RemovableSingularityLean.IntrinsicFlux
