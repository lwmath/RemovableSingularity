/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandIterateRegular
public import RemovableSingularityLean.Weights.BandFirstWeight

/-!
# The first normalized C¹ weight on the selected sequence

§6. Combine positivity and normalization
of the actual first update with differentiability of every
subsequent count up to the next positivity check for the normalizing factor.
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

theorem band_first_c1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : Set E3} {α : ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) (hstart : bandStart S α) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
      (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
      ∀ {J ε : ℝ}, 0 < J → ε ∈ Ioc (0:ℝ) 1 →
      ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
      (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) →
      ∀ᶠ q in atTop, ∀ c ∈ Ico (0:ℝ) 1,
        let M := initialScale (j q)
        let W := bandIterate S α ε M δ k J c
        let Φ := fun i => countPhi S (W i) k (bandExponent α c i) (δ (i+1)*M) J
        let R := countCore S M δ 1
        let A := countDomain S M δ 1
        (∫ x in R, W 1 x ∂radialMeasure) = 1 ∧ (∀ x ∈ A, 0 < W 1 x) ∧
        bandRegular X S A (Φ 0) ∧ bandRegular X S A (W 1) ∧
        bandRegular X S (countDomain S M δ 2) (Φ 1) ∧
        bandRegular X S (countDomain S M δ 2) (W 2) := by
  obtain ⟨_,_,_,_,_,_,_,j,hj,ht,hinit,hweight⟩ := band_first_weight hs hp h hstart ha ha'
  refine ⟨j,hj,ht,?_⟩
  intro k hk hk' hnn hone he J ε hJ hε δ hd hstep
  have hm := initial_scale_top.comp hj.tendsto_atTop
  filter_upwards [hinit ε hε 0 1 zero_lt_one,hweight hk hk' hnn hone he hJ hε hd hstep,
    hm.eventually (band_iterate_regular X hs hp h hd hstep 2 hk hk' hnn hone hJ)]
    with q hq hq' hreg
  intro c hc M W Φ R A
  obtain ⟨hz,_,_,_,h1,_⟩ := hq'.2.2.2 c hc.1
  have hr := hreg α ε c ha hc.2 hq.1
  obtain ⟨_,_,hφ₀,_⟩ := hr 0 (by decide) (by simp)
  have he0 : bandExponent α c 0 = α := by simp [bandExponent]
  have hz' : 0 < countNormalizer R (W 0) (Φ 0) c := by
    unfold Φ
    rw [he0]
    exact hz
  obtain ⟨hpos,hc₁,hφ₁,hc₂⟩ := hr 1 (by decide) (by
    intro l hl
    have hl' : l = 0 := Nat.lt_one_iff.mp hl
    subst l
    exact hz')
  refine ⟨?_,hpos,hφ₀,hc₁,hφ₁,hc₂⟩
  simp only [W,bandIterate,he0]
  exact h1

end RemovableSingularityLean.Weights
