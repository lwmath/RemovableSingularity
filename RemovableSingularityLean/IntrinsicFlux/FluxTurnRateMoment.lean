/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted square of the continuous rate before translation

§5. Use the existing radial moment and
curvature energy. This step does not use a moving supremum.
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

private theorem flux_turn_rate_square (S : Set E3) (s f : E3 → ℝ) (x : E3)
    (hs : 0 ≤ s x) :
    (E |f x| * fluxTurnRate S s x)^2 ≤ 2 * (fluxMoments S s f x + fluxEnergy S f x) := by
  let u := fluxError S s x
  have ha := gapBaseCurvature_nonneg S x
  have hb := mul_le_mul_of_nonneg_left (add_sq_le (a := |u|) (b := gapBaseCurvature S x))
    (sq_nonneg (f x))
  rw [sq_abs] at hb
  have h₁ : 0 ≤ f x ^ 2 * (|u| / s x + u^2) := by positivity
  have h₂ : 0 ≤ ‖gapBaseGradient S f x‖ ^ 2 + (1 + gapBaseCurvature S x ^ 2) * f x ^ 2 :=
    by positivity
  unfold fluxTurnRate fluxEnergy fluxMoments
  change (E |f x| * E (|u| + gapBaseCurvature S x))^2 ≤
    2 * (E (f x ^ 2 * (|u| / s x + u^2)) + _)
  rw [mul_pow,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ |u| + gapBaseCurvature S x),
    ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_add h₁ h₂]
  conv_rhs =>
    lhs
    rw [← show E 2 = 2 by norm_num]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have he : 0 ≤ f x ^ 2 * (|u| / s x) := by positivity
  have hg := sq_nonneg ‖gapBaseGradient S f x‖
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [hb,he,hg,sq_nonneg (f x)])

theorem flux_turn_rate_moment {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (hl : LocallyLipschitzOn S f)
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let s := fluxRadius S P d k
    let h := (fluxTurnInterior S P V d k A).indicator (fluxTurnRate S s)
    let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
    let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
    (∫⁻ x in fluxOmega S P d k, (E |f x| * h x)^2 ∂surfaceMeasure E3) ≤
      2 * (D₀ * W + W) := by
  intro s h W D₀
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,hm,_,_,_,_,hint,_⟩ := htest hl hf
  have hΩ : fluxOmega S P d k ⊆ S := fun _ h => h.1
  refine le_trans ?_ (mul_le_mul_right (add_le_add hint (lintegral_mono_set hΩ)) _)
  rw [← lintegral_add_left' hm,← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine lintegral_mono fun x => ?_
  exact (pow_le_pow_left' (mul_le_mul_right (indicator_le_self _ _ x) _) 2).trans
    (flux_turn_rate_square S s f x ENNReal.toReal_nonneg)

end RemovableSingularityLean.IntrinsicFlux
