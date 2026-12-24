/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSheetBound
public import RemovableSingularityLean.Weights.BandFixedCosts

/-!
# Quantitative costs on the stable surface

§6. Apply the logarithmic height
estimate on the actual frames. Only positive preceding levels
require the provisional interior moment.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

open RemovalCriteria

open Real

theorem band_sheet_costs (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {α : ℝ} (hstart : bandStart S α) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ 0 < C₀ ∧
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
      ∀ {ϑ K₁ : ℝ}, 0 < ϑ → ϑ < α → C₀ ≤ K₁ →
      let B₀ := exp (2 * log (2 * α / ϑ)) * (1 + (A+1)*α + log (2 * α / ϑ))
      ∃ C : ℝ, 1 ≤ C ∧
      ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
      (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
      ∀ {J ε : ℝ}, 0 < J → ε ∈ Ioc (0:ℝ) 1 →
      ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
      (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) →
      ∀ c ∈ Ico (0:ℝ) 1, ∀ N : ℕ, N * c ≤ log (2 * α / ϑ) →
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
      (∀ i ≤ N, ∀ x ∈ countDomain S M δ i,
        relativeCurvatureRadius S x * ‖bandZ S (W i) (bandExponent α c i) x‖ ≤ B₀) ∧
      ∀ i < N,
      (∀ l ≤ i, 0 < l →
        IntegrableOn (bandMomentDensity S (W l) φ η M δ l) (countInterior S M δ l) radialMeasure ∧
        (∫ x in countInterior S M δ l, bandMomentDensity S (W l) φ η M δ l x ∂radialMeasure) ≤ K₁) →
      bandStepCosts S M δ i W₀ (W i) k α J c φ η C H τ := by
  obtain ⟨A,hA,hY⟩ := band_sheet_bound hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  have h := band_neighbors hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  exact ⟨A,hA,band_fixed_costs hs hp h hstart ha ha' hA.le hY⟩

end RemovableSingularityLean.Weights
