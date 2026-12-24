/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHitTurn
import Mathlib.Tactic.NormNum

/-!
# Surface bound for a density controlled by the weighted crossings

§5. Disintegrate the density after subtracting the
gradient error. The fixed-level count includes repeated circuits
and the area factor occurs once.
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

theorem flux_hit_budget {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    {f : E3 → ℝ} (hl : LocallyLipschitzOn S f)
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    {W : E3 → ℝ≥0∞}
    (hbuf : ∀ x ∈ S, W x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (hm : AEMeasurable W ((surfaceMeasure E3).restrict (fluxOmega S P d k))) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let w := fluxHitWeight S V s f d L g
    let Y := fun r => fluxShiftCost (fun j => L j r) (FluxArcNext L g r) (2*π*r) (w r)
    (∀ᵐ r : ℝ, ∀ i x, x ∈ Ioo 0 (L i r) → W (g i (r,x)) ≤ 2 * (Y r i x / E r)) →
    (∫⁻ x in fluxOmega S P d k, W x ∂surfaceMeasure E3) ≤
      E svAreaFactor * (2 * (E (2*π) * fluxTraceSum Z A T (fun x => f x ^ 2 / s x))) := by
  intro Z s w Y hw
  have hZ : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hZ.fintype
  have hh := flux_hit_turn hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha hl hf
  rw [flux_open_sum ha hbuf hm]
  refine mul_le_mul_right (le_trans ?_ (mul_le_mul_right hh 2)) _
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine lintegral_mono_ae ?_
  filter_upwards [hw] with r hr
  rw [div_eq_mul_inv,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  have hi : Measurable (Y r i) := flux_shift_cost_measurable _ _ _ _ _
  change (∫⁻ x in Ioo 0 (L i r), W (g i (r,x))) ≤
    2 * ((∫⁻ x in Ioo 0 (L i r), Y r i x) * (E r)⁻¹)
  rw [← lintegral_mul_const _ hi,← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
  simpa only [div_eq_mul_inv] using hr i x hx

end RemovableSingularityLean.IntrinsicFlux
