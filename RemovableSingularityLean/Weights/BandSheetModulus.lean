/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphIteration
public import RemovableSingularityLean.Weights.BandSheetIteration
import Mathlib.Tactic.Positivity

/-!
# Uniform scaled gradient modulus along the selected sequence

§6. The sequence precedes the choice of iteration parameters.
The Hölder constant and disk size precede the choice of scale and center.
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

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem band_sheet_modulus (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
      ∀ {κ : ℝ → ℝ}, ContDiff ℝ 1 κ → Function.support κ ⊆ Icc (-1) 1 →
      (∀ v, 0 ≤ κ v) → (∫ v, κ v = 1) → Function.Even κ →
      ∀ {J ε : ℝ}, 1 ≤ J → ε ∈ Ioc (0:ℝ) 1 →
      ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
      (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) →
      ∀ c ∈ Ico (0:ℝ) 1, ∀ L : ℕ, ∀ γ ∈ Ioo (0:ℝ) 1, ∀ i ≤ L,
      let B₁ := Real.exp (2*L*c) * (ε + (A+1)*α + L*c*1)
      ∃ η H : ℝ, 0 < η ∧ 0 < H ∧ ∀ᶠ q in atTop,
      let M := initialScale (j q)
      let W := bandIterate S α ε M δ κ J c
      let Z := bandZ S (W i) (bandExponent α c i)
      bandPathModulus S (countDomain S M δ i) Z γ η H ∧
      ∀ x ∈ S ∩ initialBand M (-(100*i) - 1),
        (i = 0 ∨ bandCutoff (δ i*M) ≤ relativeCurvatureRadius S x) →
        let s := cappedRadius S (‖x‖/100) x
        ∃ (e : E3) (j : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
          ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) ∧
          tubeWallUnit S x e (s/2048) j u ∧ u 0 = 0 ∧
          let g := fun y => x + (s/2048) • (j y + u y • e)
          let D := ball (0:Plane) (min 1 (η/2))
          let d := relativeCurvatureRadius S x
          (∀ y ∈ D, g y ∈ countDomain S M δ i ∧ d * ‖Z (g y)‖ ≤ 4*B₁) ∧
          ∀ p ∈ D, ∀ q ∈ D, d * ‖Z (g p) - Z (g q)‖ ≤ 4*H * dist p q ^ γ := by
  obtain ⟨A,hA,η₀,C,hη₀,hη₁,hC,j,hj,ht,hinit,hiter⟩ :=
    band_sheet_iteration hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable hstart ha ha'
  refine ⟨A,hA,η₀,C,hη₀,hη₁,hC,j,hj,ht,hinit,?_⟩
  intro κ hc hsup hn hone hev J ε hJ hε δ hd hstep c hc' L γ hγ i hi B₁
  have hB : 0 ≤ B₁ := by
    have hε₀ := hε.1
    have hc₀ := hc'.1
    unfold B₁
    positivity
  obtain ⟨η,H,hη,hH,hm⟩ := band_graph_iteration hN hW he hG htarget hk hsub hfin hball
    hs hp hstat hstable hc hsup hn hone hγ ε ha ha' hJ hB hc' hd hstep L i hi
  refine ⟨η,H,hη,hH,?_⟩
  have hscale := initial_scale_top.comp hj.tendsto_atTop
  filter_upwards [hinit ε hε 0 1 zero_lt_one,hscale.eventually hm,
    hiter hc.continuous hsup hn hone hev (zero_lt_one.trans_le hJ) hε hd hstep c hc' L
      1 zero_lt_one] with q hmass hm' hw
  exact hm' hmass.1 (hw i hi).1 (fun l hl => (hw l (hl.trans hi)).2.2.2.2.2.2)


end RemovableSingularityLean.Weights
