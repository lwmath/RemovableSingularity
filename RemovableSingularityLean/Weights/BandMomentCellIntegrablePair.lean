/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
public import RemovableSingularityLean.LocalGeometry.SVArea
public import RemovableSingularityLean.Weights.BandMomentSlope
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrability of the mixed tensor pairings

§7. Only the physical flux needs to be continuous. The
two diagonal energies control each mixed term on the active set.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3
local notation "Q" => ℝ × ℝ
local notation "U" => ball (0:E3) 1


private theorem band_moment_cell_young {P : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    {Y : E3} {A : ℝ} (Z : E3) (f g : ℝ)
    (hp : ∀ v, 0 ≤ P v v) (hs : ∀ v, P v Y = P Y v) (ha : P Y Y ≤ A) :
    |f*g*P Y Z| ≤ f^2*A + g^2*P Z Z := by
  have h₁ := hp (f • Y - g • Z)
  have h₂ := hp (f • Y + g • Z)
  simp only [map_sub,map_add,map_smul,sub_apply,add_apply,smul_apply,smul_eq_mul,hs Z]
    at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left ha (sq_nonneg f)
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₃],by linarith only [h₁,h₂,h₃]⟩

theorem band_moment_cell_integrable_pair {S B : Set E3} {F : E3 → E3 → ℝ}
    {Y Z : E3 → E3} {A f g : E3 → ℝ}
    (hm : MeasurableSet B) (hf : ContinuousOn f B) (hg : ContinuousOn g B)
    (hy : ContinuousOn (fun x => svAreaFactor • fluxIntrinsicTensor F S x (Y x)) B)
    (hz : AEMeasurable Z ((μ).restrict B)) :
    let P := fun x => joP F (x,gapBaseNormal S x x)
    (∀ x ∈ B, (∀ v, 0 ≤ P x v v) ∧ (∀ v, P x v (Y x) = P x (Y x) v) ∧
      P x (Y x) (Y x) ≤ A x) →
    IntegrableOn (fun x => f x^2 * A x) B μ →
    IntegrableOn (fun x => g x^2 * P x (Z x) (Z x)) B μ →
      IntegrableOn (fun x => f x*g x*P x (Y x) (Z x)) B μ := by
  intro P hp ha hb
  have hy' : ContinuousOn (fun x => fluxIntrinsicTensor F S x (Y x)) B := by
    have h := (continuousOn_const (c := svAreaFactor⁻¹)).smul hy
    exact h.congr fun x _ => (inv_smul_smul₀ svAreaFactor_pos.ne' _).symm
  have hi : AEMeasurable (fun x => f x*g x*P x (Y x) (Z x)) ((μ).restrict B) := by
    refine (((hf.mul hg).aemeasurable hm).mul
      ((hy'.aemeasurable hm).inner (𝕜 := ℝ) hz)).congr ?_
    filter_upwards with x
    simp only [Pi.mul_apply,fluxIntrinsicTensor,fluxTensor,InnerProductSpace.toDual_symm_apply,P]
  refine (ha.add hb).mono' hi.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  obtain ⟨hp',hs,ha'⟩ := hp x hx
  rw [Real.norm_eq_abs]
  exact band_moment_cell_young _ _ _ hp' hs ha'

theorem band_moment_cell_integrable_slope {B : Set E3} {φ : ℝ → ℝ} {η : ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (t : ℝ)
    {s r U₀ : E3 → ℝ} (hm : MeasurableSet B) (hs : ContinuousOn s B) (hr' : ContinuousOn r B)
    (hs₀ : ∀ x ∈ B, 0 < s x) (hr₀ : ∀ x ∈ B, 0 < r x) :
    let b := bandMomentSlope φ η t
    IntegrableOn (fun x => U₀ x * b (s x)) B μ → IntegrableOn (fun x => U₀ x * b (r x)) B μ := by
  intro b hi
  have hp (x : ℝ) : 0 < b x :=
    (half_pos hη).trans_le (band_moment_slope hc hmon hl hr hη t x).1
  have hb (w : E3 → ℝ) (hw : ContinuousOn w B) (h₀ : ∀ x ∈ B, 0 < w x) :
      ContinuousOn (fun x => b (w x)) B :=
    continuousOn_const.mul (continuousOn_const.add (hc.continuous.comp_continuousOn
      (continuousOn_const.mul ((hw.log (fun _ hx => (h₀ _ hx).ne')).sub continuousOn_const))))
  have h : AEMeasurable (fun x => b (r x) / b (s x)) ((μ).restrict B) :=
    ((hb r hr' hr₀).div (hb s hs hs₀) (fun x _ => (hp (s x)).ne')).aemeasurable hm
  have hbound : ∀ᵐ x ∂(μ).restrict B, ‖b (r x) / b (s x)‖ ≤ 2 := by
    filter_upwards with x
    rw [Real.norm_of_nonneg (div_pos (hp _) (hp _)).le,div_le_iff₀ (hp _)]
    exact (band_moment_slope hc hmon hl hr hη t (r x)).2.trans
      (by linarith only [(band_moment_slope hc hmon hl hr hη t (s x)).1])
  refine (hi.bdd_mul h.aestronglyMeasurable hbound).congr ?_
  filter_upwards with x
  change b (r x) / b (s x) * (U₀ x * b (s x)) = _
  rw [mul_left_comm,div_mul_cancel₀ _ (hp _).ne']

end RemovableSingularityLean.Weights
