/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCoreVolume
public import RemovableSingularityLean.Weights.BandNormalizers
public import RemovableSingularityLean.Weights.BandAlternative

/-!
# Normalized positive weights at all finite levels

§6. Retain the
initial subsequence and all its initial estimates. This proves
existence, mass one and regularity, without the later uniform
moment bound in the induction proposition.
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

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}
open RemovalCriteria
variable {α ρ : ℝ}

theorem band_all_weights (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) (hstart : bandStart S α) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ η₀ C : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ 0 < C ∧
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
      ∀ c ∈ Ico (0:ℝ) 1, ∀ N : ℕ, ∀ᶠ q in atTop,
      let M := initialScale (j q)
      let W := bandIterate S α ε M δ k J c
      let Φ := fun i => countPhi S (W i) k (bandExponent α c i) (δ (i+1)*M) J
      ∀ i ≤ N, (∀ l < i, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) ∧
        IntegrableOn (W i) (countCore S M δ i) radialMeasure ∧
        (∫ x in countCore S M δ i, W i x ∂radialMeasure) = 1 ∧
        (∀ x ∈ countDomain S M δ i, 0 < W i x) ∧
        bandRegular E3 S (countDomain S M δ i) (W i) ∧
        (i < N → bandRegular E3 S (countDomain S M δ (i+1)) (Φ i)) := by
  obtain ⟨η,K,hη,hη',hK,j,hj,ht,hinit⟩ := hstart
  refine ⟨η,K,hη,hη',hK,j,hj,ht,hinit,?_⟩
  intro k hk hk' hnn hone he J ε hJ hε δ hd hstep c hc N
  have hm := initial_scale_top.comp hj.tendsto_atTop
  filter_upwards [hinit ε hε 0 1 zero_lt_one,
    hm.eventually (band_core_volume hs hp hd N hη hε.1 K),
    hm.eventually (band_normalizers hs hp h hd hstep N hk hk' hnn hone he hJ ha ha' hc.1 hc.2),
    hm.eventually (band_iterate_regular E3 hs hp h hd hstep (N+1) hk hk' hnn hone hJ)]
    with q hq hvol hmass hreg
  intro M W Φ i hi
  obtain ⟨hm₀,_,_,hi₀,h₁,hw,hg,hg',htail⟩ := hq
  have hv := hvol _ (fun x hx => (hw x hx).1.le) hi₀ h₁ hg hg' htail
  obtain ⟨hz,hint,hunit⟩ := hmass ε hm₀ hi₀ h₁ hv i hi
  obtain ⟨hpos,hc',hφ,_⟩ := hreg α ε c ha hc.2 hm₀ i (Nat.lt_succ_of_le hi) hz
  exact ⟨hz,hint,hunit,hpos,hc',fun _ => hφ⟩

end RemovableSingularityLean.Weights
