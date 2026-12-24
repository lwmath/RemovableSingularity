/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandChartFamily
public import RemovableSingularityLean.Weights.BandWeightC1

/-!
# Continuous differentiability on the actual count domain

§6. Test against arbitrary C¹ parametrizations in the
surface. Their base points must lie in the stated domain.
Every moving hit is another such parametrization for the
preceding weight.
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

variable {S : Set E3} {k : ℝ → ℝ} {J α ε c : ℝ}

@[expose] def bandRegular (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S R : Set E3) (W : E3 → ℝ) : Prop :=
  ∀ (p : X → E3) (z : X), ContDiffAt ℝ 1 p z → (∀ᶠ w in 𝓝 z, p w ∈ S) →
    p z ∈ R → ContDiffAt ℝ 1 (fun w => W (p w)) z

theorem band_regular (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ)
    (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hJ : 0 < J) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ W : E3 → ℝ,
      (∀ y ∈ countDomain S M δ i, 0 < W y) → bandRegular X S (countDomain S M δ i) W →
      ∀ θ : ℝ, 0 < θ → ∀ (U : Set E3) (c : ℝ),
      let Φ := countPhi S W k θ (δ (i+1)*M) J
      let R := countDomain S M δ (i+1)
      bandRegular X S R Φ ∧ bandRegular X S R (countWeight U W Φ c) := by
  filter_upwards [band_chart_family X hs hp h hd hstep N] with M hM
  intro i hi W hw hreg θ hθ U c Φ R
  have he (p : X → E3) (z : X) (hc : ContDiffAt ℝ 1 p z)
      (hm : ∀ᶠ w in 𝓝 z, p w ∈ S) (hx : p z ∈ R) :
      ContDiffAt ℝ 1 (fun w => Φ (p w)) z ∧
        ContDiffAt ℝ 1 (fun w => countWeight U W Φ c (p w)) z := by
    obtain ⟨n,s,a,_,hsign,h0,_,ha,hzero,hc',hcov⟩ := hM i hi p z hc hm hx
    have hinj : Set.InjOn (fun y => a y z) s :=
      fun y hy b hb h' => (ha y hy).symm.trans (h'.trans (ha b hb))
    refine band_weight_c1 hθ hJ hk hsupp hn hone h0 hinj hzero hcov
      (W := W) (fun y hy => hw _ (hc' y hy).2.2.2) (fun y hy => (hc' y hy).1)
      ?_ hsign U c
    intro y hy
    obtain ⟨_,h₁,h₂,h₃⟩ := hc' y hy
    exact hreg _ _ h₁ h₂ h₃
  exact ⟨fun p z hc hm hx => (he p z hc hm hx).1,fun p z hc hm hx => (he p z hc hm hx).2⟩

end RemovableSingularityLean.Weights
