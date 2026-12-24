/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBaseSum
public import RemovableSingularityLean.Weights.BandAlternative
public import RemovableSingularityLean.Weights.BandRange

/-!
# Uniform mass and update bounds at the first count

§6. Fix a single bound and a single sequence before
the kernel, its width, smoothing and band scales at fixed α. Apply the
actual inverse moment with zero padding.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

theorem band_first_phi {S : Set E3} {α : ℝ} (hs : embedded_surface S)
    (hp : proper_in S P₀) (h : bandNeighbors S) (hstart : bandStart S α)
    (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ η K C : ℝ, 0 < η ∧ η < 1 ∧ 0 < K ∧ 1 ≤ C ∧ ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      (∀ ε ∈ Ioc (0:ℝ) 1, ∀ b : ℝ, ∀ γ : ℝ, 0 < γ → ∀ᶠ i in atTop,
        let M := initialScale (j i)
        let W := initialWeight S α ε M
        let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η))
        0 < initialMass S α ε M ∧
        Real.exp (-γ * M) ≤ (initialMass S α ε M)⁻¹ ∧
        (initialMass S α ε M)⁻¹ ≤ Real.exp (γ * M) ∧
        IntegrableOn W (S ∩ initialBand M 0) radialMeasure ∧
        (∫ x in S ∩ initialBand M 0, W x ∂radialMeasure) = 1 ∧
        (∀ x ∈ S, 0 < W x ∧
          ‖‖x‖ • gapBaseGradient S (fun y => Real.log (W y)) x -
            α • (‖x‖ • gapBaseGradient S (fun y => Real.log ‖y‖) x)‖ ≤ ε) ∧
        IntegrableOn g (S ∩ initialBand M b) radialMeasure ∧
        (∫ x in S ∩ initialBand M b, g x ∂radialMeasure) ≤ K ∧
        ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M b →
          (∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
          (∫ x in S ∩ A, g x ∂radialMeasure) ≤ K * Real.exp (-ε * M / 5)) ∧
      ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
      (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
      ∀ {J ε : ℝ}, 0 < J → ε ∈ Ioc (0:ℝ) 1 →
      ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
      (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) →
      ∀ᶠ q in atTop,
        let M := initialScale (j q)
        let W := initialWeight S α ε M
        let L := δ 1*M
        let T := bandLength L
        ∀ x ∈ countDomain S M δ 1,
        ∀ n : E3, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
        (∑ t ∈ bandSupport S x n T, bandMass W x n t) ≤ C ∧
        -log C ≤ bandPhi S W k α L J x n ∧ bandPhi S W k α L J x n ≤ L := by
  obtain ⟨B,_,hsum⟩ := band_base_sum
  obtain ⟨η,K,hη,hη',hK,j,hj,ht,hinit⟩ := hstart
  let C := max 1 (B * K)
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨η,K,C,hη,hη',hK,hc,j,hj,ht,hinit,?_⟩
  intro k hk hk' hnn hone he J ε hJ hε δ hd hstep
  have hm := initial_scale_top.comp hj.tendsto_atTop
  have hr := band_phi_bounds hs hp h hd hstep 1 hk hk' hnn hone he hJ ha ha'
    le_rfl zero_lt_one
  filter_upwards [hinit ε hε 0 1 zero_lt_one,hm.eventually (hsum hs hp h hd hstep),
    hm.eventually hr] with q hq hq' hq''
  intro M W L T x hx n hn
  obtain ⟨hmass,_,_,_,_,hw,hint,hbound,_⟩ := hq
  have hline := (hq' ⟨ha.le,ha'⟩ ⟨hε.1.le,hε.2⟩ hη hK.le hmass hint hbound x hx n hn).trans
    (le_max_right 1 _)
  obtain ⟨hu,hl⟩ := hq'' 0 (by simp) W (fun y hy => (hw y hy.1.1).1) x hx n hn
  have heq : bandExponent α 0 0 = α := by simp [bandExponent]
  rw [heq] at hu hl
  exact ⟨hline,hl C hc hline,hu⟩

end RemovableSingularityLean.Weights
