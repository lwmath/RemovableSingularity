/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPrefixCosts
public import RemovableSingularityLean.Weights.BandAllWeights

/-!
# Normalization and transition costs on the selected sequence

§6. Keep the original witnesses and all normalized
weights on one sequence. The gradient budget and the provisional
interior moment precede the choice of the common count constant.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory RemovalCriteria
open scoped RealInnerProductSpace ContDiff
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {W V : E3 → ℝ} {k φ : ℝ → ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {M η ε B C K D H τ J c α : ℝ}

theorem band_selected_costs (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) (hstart : bandStart S α) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ 0 < C₀ ∧
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      (∀ ε ∈ Ioc (0:ℝ) 1, ∀ b : ℝ, ∀ γ : ℝ, 0 < γ → ∀ᶠ i in atTop,
        let M := initialScale (j i)
        let W := initialWeight S α ε M
        let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η₀))
        0 < initialMass S α ε M ∧
        Real.exp (-γ * M) ≤ (initialMass S α ε M)⁻¹ ∧
        (initialMass S α ε M)⁻¹ ≤ Real.exp (γ * M) ∧
        IntegrableOn W (S ∩ initialBand M 0) radialMeasure ∧
        (∫ x in S ∩ initialBand M 0, W x ∂radialMeasure) = 1 ∧
        (∀ x ∈ S, 0 < W x ∧
          ‖‖x‖ • gapBaseGradient S (fun y => Real.log (W y)) x -
            α • (‖x‖ • gapBaseGradient S (fun y => Real.log ‖y‖) x)‖ ≤ ε) ∧
        IntegrableOn g (S ∩ initialBand M b) radialMeasure ∧
        (∫ x in S ∩ initialBand M b, g x ∂radialMeasure) ≤ C₀ ∧
        ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M b →
          (∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
          (∫ x in S ∩ A, g x ∂radialMeasure) ≤ C₀ * Real.exp (-ε * M / 5)) ∧
      ∀ {B K : ℝ}, 0 ≤ B → C₀ ≤ K → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
      (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
      ∀ {J ε : ℝ}, 0 < J → ε ∈ Ioc (0:ℝ) 1 →
      ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
      (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) →
      ∀ c ∈ Ico (0:ℝ) 1, ∀ N : ℕ,
      ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
      (∀ x, 0 ≤ x → φ x = 1) → ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
      c < (1/1000) * η / 8 → 40 * δ 1 ≤ ε →
      ∀ {H τ : ℝ}, 2 ≤ H → 0 < τ → 3 * τ ≤ 1 / 2 → ∀ᶠ q in atTop,
      let M := initialScale (j q)
      let W := bandIterate S α ε M δ k J c
      let W₀ := initialWeight S α ε M
      let Φ := fun i => countPhi S (W i) k (bandExponent α c i) (δ (i+1)*M) J
      (∀ i ≤ N, (∀ l < i, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) ∧
        IntegrableOn (W i) (countCore S M δ i) radialMeasure ∧
        (∫ x in countCore S M δ i, W i x ∂radialMeasure) = 1 ∧
        (∀ x ∈ countDomain S M δ i, 0 < W i x) ∧
        bandRegular E3 S (countDomain S M δ i) (W i) ∧
        (i < N → bandRegular E3 S (countDomain S M δ (i+1)) (Φ i))) ∧
      ∀ i < N, (∀ l ≤ i, ∀ x ∈ countDomain S M δ l,
        relativeCurvatureRadius S x * ‖bandZ S (W l) (bandExponent α c l) x‖ ≤ B) →
      (∀ l ≤ i, 0 < l →
        IntegrableOn (bandMomentDensity S (W l) φ η M δ l) (countInterior S M δ l) radialMeasure ∧
        (∫ x in countInterior S M δ l, bandMomentDensity S (W l) φ η M δ l x ∂radialMeasure) ≤ K) →
      bandStepCosts S M δ i W₀ (W i) k α J c φ η C H τ := by
  obtain ⟨η₀,C₀,hη₀,hη₀',hC₀,j,hj,ht,hinit,hw⟩ := band_all_weights hs hp h hstart ha ha'
  refine ⟨η₀,C₀,hη₀,hη₀',hC₀,j,hj,ht,hinit,?_⟩
  intro B K hB hK
  obtain ⟨C,hC,hq⟩ := band_prefix_costs hB (hC₀.le.trans hK)
  refine ⟨C,hC,?_⟩
  intro k hk hk' hnn hone he J ε hJ hε δ hd hstep c hc N φ hf hmon hl hr η hη hη'
    hc' hsmall H τ hH hτ hτ'
  have hm := initial_scale_top.comp hj.tendsto_atTop
  filter_upwards [hinit ε hε 0 1 zero_lt_one,hw hk hk' hnn hone he hJ hε hd hstep c hc N,
    hm.eventually (hq hs hp h hd hstep N hk hk' hnn hone he hJ ha ha' hc.1 hc.2 hf hmon hl hr
      hη hτ hτ' hH hsmall hη₀ hC₀.le hη' hK hc')] with q hi hw' hp'
  intro M W W₀ Φ
  obtain ⟨_,_,_,_,_,hw₀,hg,hg',htail⟩ := hi
  refine ⟨hw',hp' (fun x hx => (hw₀ x hx).1) hg htail hg' ?_⟩
  intro i hi
  obtain ⟨_,h₁,h₂,h₃,h₄,_⟩ := hw' i hi
  exact ⟨h₁,h₂,h₃,h₄⟩

end RemovableSingularityLean.Weights
