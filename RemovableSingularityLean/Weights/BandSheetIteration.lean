/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSheetBound
public import RemovableSingularityLean.Weights.BandAllWeights
public import RemovableSingularityLean.Weights.BandIterateBound

/-!
# Weighted gradient estimate for all actual normalized weights

§6. Choose the graph constant and
initial subsequence before the iteration parameters. No positivity
or logarithmic height gradient estimate is assumed for an update.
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

theorem band_sheet_iteration (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {α : ℝ} (hstart : bandStart S α) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∃ η₀ C : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ 0 < C ∧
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
        (∫ x in S ∩ initialBand M b, g x ∂radialMeasure) ≤ C ∧
        ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M b →
          (∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
          (∫ x in S ∩ A, g x ∂radialMeasure) ≤ C * Real.exp (-ε * M / 5)) ∧
      ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
      (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
      ∀ {J ε : ℝ}, 0 < J → ε ∈ Ioc (0:ℝ) 1 →
      ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
      (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) →
      ∀ c ∈ Ico (0:ℝ) 1, ∀ N : ℕ, ∀ ρ : ℝ, 0 < ρ → ∀ᶠ q in atTop,
      let M := initialScale (j q)
      let W := bandIterate S α ε M δ k J c
      let Φ := fun i => countPhi S (W i) k (bandExponent α c i) (δ (i+1)*M) J
      ∀ i ≤ N, (∀ l < i, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) ∧
        IntegrableOn (W i) (countCore S M δ i) radialMeasure ∧
        (∫ x in countCore S M δ i, W i x ∂radialMeasure) = 1 ∧
        (∀ x ∈ countDomain S M δ i, 0 < W i x) ∧
        bandRegular E3 S (countDomain S M δ i) (W i) ∧
        (i < N → bandRegular E3 S (countDomain S M δ (i+1)) (Φ i)) ∧
        ∀ x ∈ countDomain S M δ i, relativeCurvatureRadius S x * ‖bandZ S (W i)
          (bandExponent α c i) x‖ ≤ Real.exp (2*N*c) * (ε + (A+1)*α + N*c*ρ) := by
  obtain ⟨A,hA,hY⟩ := band_sheet_bound hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  have h := band_neighbors hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  obtain ⟨η,C,hη,hη',hC,j,hj,ht,hinit,hw⟩ := band_all_weights hs hp h hstart ha ha'
  refine ⟨A,hA,η,C,hη,hη',hC,j,hj,ht,hinit,?_⟩
  intro k hk hk' hnn hone he J ε hJ hε δ hd hstep c hc N ρ hρ
  have hm := initial_scale_top.comp hj.tendsto_atTop
  filter_upwards [hinit ε hε 0 1 zero_lt_one,hw hk hk' hnn hone he hJ hε hd hstep c hc N,
    hm.eventually (hY hd N),hm.eventually (band_iterate_bound hs hp h hd hstep N
      hk hk' hnn hone hJ ha ha' hc.1 hc.2 hA.le hε.1.le hρ)] with q hq hw' hY' hh
  intro M W Φ i hi
  obtain ⟨hz,hint,hunit,hpos,hreg,hφ⟩ := hw' i hi
  refine ⟨hz,hint,hunit,hpos,hreg,hφ,?_⟩
  intro x hx
  have hb := hh hq.1 (fun z hz => (hq.2.2.2.2.2.1 z hz).2) hY' i hi hz x hx
  exact hb.trans (band_budget_bound ha hc.1 hc.2 hA.le hε.1.le hρ.le hi)

end RemovableSingularityLean.Weights
