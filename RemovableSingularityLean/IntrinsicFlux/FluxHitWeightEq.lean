/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHitJumpEq
import Mathlib.Tactic.Positivity

/-!
# The weighted jump in the crossing count

§5. The hit weight already contains one inverse
radius. At every corner with nonzero test value the support
condition gives the clearance needed for the diameter formula.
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

theorem flux_hit_weight_eq {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    {f : E3 → ℝ} (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let s := fluxRadius S P d k
    let J := fluxHitJump A T ε b c L g
    let w := fluxHitWeight S V s f d L g
    ∀ᵐ r : ℝ, ∀ i, (E |f (g i (r,L i r))|)^2 * J r i = E r * w r i := by
  intro s J w
  filter_upwards [flux_hit_jump_eq hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha]
    with r hr
  intro i
  let x := g i (r,L i r)
  let I := {j | 0 < L j r ∧ g j (r,L j r) ∈ fluxLevelCorners S V s d r}
  by_cases hi : 0 < L i r
  case neg =>
    have hn : i ∉ I := fun h => hi h.1
    have hz : J r i = 0 := by
      unfold J fluxHitJump
      refine tsum_eq_zero_iff.mpr fun m => ?_
      apply indicator_of_notMem
      exact fun h => hi h.1.1
    unfold w fluxHitWeight
    dsimp only
    rw [hz,mul_zero,indicator_of_notMem hn,mul_zero]
  obtain ⟨he,hpos,hzero,hdiam⟩ := hr i hi
  unfold J
  by_cases hx : x ∈ fluxInterface S s
  case neg =>
    have hn : i ∉ I := fun h => hx h.2.1
    unfold w fluxHitWeight
    dsimp only
    rw [hzero hx,mul_zero,indicator_of_notMem hn,mul_zero]
  by_cases hn : f x = 0
  · have hz : w r i = 0 := by
      unfold w fluxHitWeight
      dsimp only
      by_cases h : i ∈ I
      · rw [indicator_of_mem h]
        change E (f x ^ 2 / s x * _) = 0
        simp [hn]
      exact indicator_of_notMem h _
    change (E |f x|)^2 * fluxHitJump A T ε b c L g r i = _
    simp [hn,hz]
  have hb := hf x hx.1 hn
  have hm : i ∈ I := ⟨hi,hx,he,hb⟩
  rw [hdiam hx hb]
  unfold w fluxHitWeight
  dsimp only
  rw [indicator_of_mem hm]
  change (E |f x|)^2 * E (Metric.diam (fluxIncoming S s x)) =
    E r * E (f x ^ 2 / s x * Metric.diam (fluxIncoming S s x))
  rw [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul hpos.le,show s x = r from he,← mul_assoc,mul_comm r,div_mul_cancel₀ _ hpos.ne']

end RemovableSingularityLean.IntrinsicFlux
