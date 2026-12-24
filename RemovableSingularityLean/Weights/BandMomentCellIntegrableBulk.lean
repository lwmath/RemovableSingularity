/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellIntegrablePair
public import RemovableSingularityLean.Weights.BandMomentComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrability on the active set

§7. The bounded ratio of the two slopes transfers the
diagonal energy for the selected radius to both mixed tests.
The radial profile ratio multiplies the same physical pairings.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3
local notation "Q" => ℝ × ℝ
local notation "U" => ball (0:E3) 1


private theorem band_moment_cell_integrable_ratio {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hlow : ∀ x, x ≤ -1 → φ x = 0)
    (hhigh : ∀ x, 0 ≤ x → φ x = 1) {η : ℝ} (hη : 0 < η) (t : ℝ)
    {B : Set E3} {s r : E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hm : MeasurableSet B) (hs : ContinuousOn s B) (hr : ContinuousOn r B)
    (hs₀ : ∀ x ∈ B, 0 < s x)
    (hbound : ∀ x ∈ B, 0 < r x ∧ s x / L ≤ r x ∧ r x ≤ s x * L) :
    let ψ := bandPsi φ η t
    let ρ := fun x => ψ (r x) / ψ (s x)
    ∀ {g : E3 → ℝ}, IntegrableOn g B μ → IntegrableOn (fun x => ρ x * g x) B μ := by
  intro ψ ρ g hg
  have hψ := (band_psi_smooth hc η t).continuousOn
  have hp (x : ℝ) : 0 < ψ x := exp_pos _
  have hρ : ContinuousOn ρ B := (hψ.comp hr (fun x hx => (hbound _ hx).1)).div
    (hψ.comp hs (fun x hx => hs₀ _ hx)) (fun _ _ => (hp _).ne')
  refine hg.bdd_mul (hρ.aestronglyMeasurable hm) (c := exp (η * log L)) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  obtain ⟨hpos,h₁,h₂⟩ := hbound x hx
  have h₀ := hs₀ x hx
  have hlog : |log (r x) - log (s x)| ≤ log L := by
    have hl := log_le_log (div_pos h₀ hL) h₁
    have hu := log_le_log hpos h₂
    rw [log_div h₀.ne' hL.ne'] at hl
    rw [log_mul h₀.ne' hL.ne'] at hu
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩
  rw [Real.norm_of_nonneg (show 0 ≤ ρ x from (div_pos (hp _) (hp _)).le)]
  exact (div_le_iff₀ (hp _)).mpr (band_psi_log_ratio hc hmon hlow hhigh hη hpos h₀ hlog t)

theorem band_moment_cell_integrable_bulk {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hlow : ∀ x, x ≤ -1 → φ x = 0)
    (hhigh : ∀ x, 0 ≤ x → φ x = 1) {η : ℝ} (hη : 0 < η) (t : ℝ)
    {S B : Set E3} {s r f A q u r₁ D₀ : E3 → ℝ} {L : ℝ} {F : E3 → E3 → ℝ}
    {Y Z G H₀ : E3 → E3} (hL : 0 < L)
    (hm : MeasurableSet B) (hs : ContinuousOn s B) (hr : ContinuousOn r B)
    (hs₀ : ∀ x ∈ B, 0 < s x)
    (hbound : ∀ x ∈ B, 0 < r x ∧ s x / L ≤ r x ∧ r x ≤ s x * L)
    (hf : ContinuousOn f B)
    (hy : ContinuousOn (fun x => svAreaFactor • fluxIntrinsicTensor F S x (Y x)) B)
    (hz : ContinuousOn Z B) (hg : ContinuousOn G B) (hh : AEMeasurable H₀ ((μ).restrict B))
    (hdiv : ∀ᵐ x ∂(μ).restrict B, -D₀ x = A x + q x + u x + r₁ x) :
    let P := fun x => joP F (x,gapBaseNormal S x x)
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := fun x => ψ (r x) / ψ (s x)
    let X := fun x => b (s x) • G x
    let U₁ := fun x => ρ x*(f x^2*A x + f x^2*(q x+u x+r₁ x))
    let W₁ := fun x => ρ x*(f x^2*P x (Y x) (Z x - b (r x) • G x) +
      f x*P x (Y x) (H₀ x))
    let V₁ := fun x => f x^2*P x (Y x) (Z x - X x)
    (∀ x ∈ B, (∀ v, 0 ≤ P x v v) ∧ (∀ v, P x v (Y x) = P x (Y x) v) ∧
      P x (Y x) (Y x) ≤ A x) →
    IntegrableOn (fun x => f x^2 * (-D₀ x)) B μ →
    IntegrableOn (fun x => f x^2 * A x) B μ →
    IntegrableOn (fun x => f x^2 * P x (Z x) (Z x)) B μ →
    IntegrableOn (fun x => f x^2 * P x (X x) (X x)) B μ →
    IntegrableOn (fun x => P x (H₀ x) (H₀ x)) B μ →
      IntegrableOn U₁ B μ ∧ IntegrableOn W₁ B μ ∧ IntegrableOn V₁ B μ := by
  intro P ψ b ρ X U₁ W₁ V₁ hp hiD hiA hiZ hiX hiH
  have hr₀ (x) (hx : x ∈ B) := (hbound x hx).1
  have hb : ContinuousOn (fun x => b (s x)) B :=
    continuousOn_const.mul (continuousOn_const.add (hc.continuous.comp_continuousOn
      (continuousOn_const.mul ((hs.log (fun _ h => (hs₀ _ h).ne')).sub continuousOn_const))))
  have hx : ContinuousOn X B := hb.smul hg
  let v := fun x => f x^2 * P x (Y x) (Z x)
  let a := fun x => f x^2 * P x (Y x) (G x)
  have hv : IntegrableOn v B μ := by
    simpa only [v,sq] using
      band_moment_cell_integrable_pair hm hf hf hy (hz.aemeasurable hm) hp hiA hiZ
  have ha : IntegrableOn (fun x => a x * b (s x)) B μ := by
    refine (band_moment_cell_integrable_pair hm hf hf hy (hx.aemeasurable hm) hp hiA hiX).congr ?_
    filter_upwards with x
    simp only [X,a,P,map_smul,smul_eq_mul]
    ring
  have ha' := band_moment_cell_integrable_slope hc hmon hlow hhigh hη t
    hm hs hr hs₀ hr₀ (U₀ := a) ha
  have hH : IntegrableOn (fun x => f x*P x (Y x) (H₀ x)) B μ := by
    have hH' : IntegrableOn (fun x => (1:ℝ)^2*P x (H₀ x) (H₀ x)) B μ := by
      simpa only [one_pow,one_mul] using hiH
    simpa only [mul_one] using band_moment_cell_integrable_pair hm hf
      (continuousOn_const (c := (1:ℝ))) hy hh hp hiA hH'
  have hρ {g : E3 → ℝ} (hi : IntegrableOn g B μ) :=
    band_moment_cell_integrable_ratio hc hmon hlow hhigh hη t hL hm hs hr hs₀ hbound hi
  refine ⟨(hρ hiD).congr ?_,(hρ ((hv.sub ha').add hH)).congr ?_,(hv.sub ha).congr ?_⟩
  · filter_upwards [hdiv] with x he
    simp only [U₁,he,ρ,ψ]
    ring
  · filter_upwards with x
    simp only [Pi.add_apply,Pi.sub_apply,v,a,W₁,P,ρ,ψ,b,map_sub,map_smul,smul_eq_mul]
    ring
  filter_upwards with x
  simp only [Pi.sub_apply,v,a,V₁,X,P,map_sub,map_smul,smul_eq_mul]
  ring

end RemovableSingularityLean.Weights
