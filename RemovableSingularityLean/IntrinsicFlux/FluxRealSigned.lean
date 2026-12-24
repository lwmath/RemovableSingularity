/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusReal
public import RemovableSingularityLean.IntrinsicFlux.FluxRealWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real form of the signed flux bound

§5. Absorb the moving curvature energy into the
coefficient of ordinary energy. Keep the signed radial integral
outside the nonnegative estimates. The scale of the positional
term and the smoothing tolerance are unchanged.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal NNReal RealInnerProductSpace
open RemovalCriteria FiniteGenus
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "Q" => ℝ × ℝ
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1

theorem flux_real_signed {S V K₀ P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hsel : FluxTurnSelection S V K₀ H d k P A T)
    {f : E3 → ℝ} (htest : LocallyLipschitzOn S f)
    (hm : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    {D₀ B W₁ : ℝ≥0∞} (hD : D₀ < ⊤) (hB : B < ⊤)
    {J I C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) :
    let s := fluxRadius S P d k
    let W := ∫⁻ y in S, fluxEnergy S f y ∂μ
    let W₀ := ∫ y in S, fluxOrdinaryEnergy S f y ∂μ
    W₁ ≤ D₀ * W →
    E (J - I) ≤ B * (W + W₁) + E C * (∫⁻ y in S, E (f y ^ 2 / s y) ∂μ) +
      E σ * (W ^ (1 / (2 : ℝ)) * (∫⁻ y in S, E ((f y / s y)^2) ∂μ) ^ (1 / (2 : ℝ))) →
    IntegrableOn (fun y => f y^2 / s y) S μ ∧ IntegrableOn (fun y => (f y / s y)^2) S μ ∧
    J ≤ I + (B * (1 + D₀)).toReal * W₀ + C * (∫ y in S, f y^2 / s y ∂μ) +
      σ * (√W₀ * √(∫ y in S, (f y / s y)^2 ∂μ)) := by
  intro s W W₀ hw h
  obtain ⟨hi,hj,he₁,he₂⟩ := flux_real_weights hs hsel htest hm
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hsel
  obtain ⟨_,_,_,_,_,_,_,hm',hf,_,_,_,_,_,_,h₂,h₁,_⟩ := ht htest hm
  have hn (x) : 0 ≤ fluxOrdinaryEnergy S f x := by unfold fluxOrdinaryEnergy; positivity
  have ha : AEMeasurable (fluxOrdinaryEnergy S f) ((μ).restrict S) :=
    hm'.ennreal_toReal.congr (ae_of_all _ fun x => ENNReal.toReal_ofReal (hn x))
  have he : W.toReal = W₀ :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) ha.aestronglyMeasurable).symm
  have hW : B * (W + W₁) ≤ B * (1 + D₀) * W := by
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_right (add_le_add le_rfl hw) _
  have hx := h.trans (add_le_add (add_le_add hW le_rfl) le_rfl)
  have ha₁ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hB
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hD⟩)) hf
  have ha₂ := ENNReal.mul_lt_top (a := E C) ENNReal.ofReal_lt_top h₁
  have ha₃ := ENNReal.mul_lt_top (a := E σ) ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hf.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) h₂.ne))
  have ha₄ := ENNReal.add_lt_top.mpr ⟨ha₁,ha₂⟩
  have hb := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_lt_top.mpr ⟨ha₄,ha₃⟩).ne).mp hx
  rw [ENNReal.toReal_add ha₄.ne ha₃.ne,ENNReal.toReal_add ha₁.ne ha₂.ne,
    ENNReal.toReal_mul,he,ENNReal.toReal_ofReal_mul _ _ hC,he₁,
    ENNReal.toReal_ofReal_mul _ _ hσ.le,
    ENNReal.toReal_mul (a := W ^ (1 / (2 : ℝ))),← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow,he,he₂,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hb
  exact ⟨hi,hj,by linarith only [hb]⟩

end RemovableSingularityLean.IntrinsicFlux
