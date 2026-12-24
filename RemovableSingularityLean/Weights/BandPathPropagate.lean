/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathStep
public import RemovableSingularityLean.Weights.BandPathGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform Hölder recursion with a common enlarged list

The bound depends on the fixed kernel, the chart geometry, the exponent,
the previous gradient bound and modulus, and the step size.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B₀" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B₀ \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "I" => Set.Icc (0:ℝ) 1

theorem band_path_propagate (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {κ : ℝ → ℝ} (hc : ContDiff ℝ 1 κ) (hsup : Function.support κ ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ κ v) (hone : ∫ v, κ v = 1) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ R : ℝ → ℝ → ℝ → ℝ, ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ {U : Set E3} {W : E3 → ℝ}
      {θ c J ℓ b H η : ℝ} {s : Finset ℝ} {X : ℝ → E3} {p : ℝ → E3 → E3}
      {n : E3 → E3} {a : ℝ → E3 → ℝ},
      (∀ y ∈ countDomain S M δ i, 0 < W y) → bandRegular E3 S (countDomain S M δ i) W →
      0 < θ → θ ≤ 1 → 1 ≤ J → 0 ≤ c → c ≤ 1 →
      let L := δ (i+1)*M
      let Φ := countPhi S W κ θ L J
      let d := relativeCurvatureRadius S (X 0)
      0 < countNormalizer U W Φ c →
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (p t) n s a) →
      (∀ t ∈ I, ∀ j ∈ s, |a j (X t)| ≤ bandIntermediate L) →
      DifferentiableOn ℝ X I → 0 < ℓ → ℓ ≤ min (1/524288) (η/4) →
      (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0)) →
      0 ≤ b → (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ b) →
      bandPathModulus S (countDomain S M δ i) (bandZ S W 0) γ η H →
      let F := countWeight U W Φ c
      d * ‖bandZ S F 0 (X 0) - bandZ S F 0 (X 1)‖ ≤ R c b H * ℓ^γ := by
  obtain ⟨C,A,_,_,h⟩ := band_path_step hN hW he hG htarget hk hsub hfin hball
    hs hp hstat hstable hc hsup hn hone
  obtain ⟨D,_,hg⟩ := band_path_geometry hN hW he hG htarget hk hsub hfin hball
    hs hp hstat hstable hγ
  let R := fun c b H : ℝ =>
    let ρ := max (max 6 (H+6)) (max D (20*(4*(b+1)) + 2*(D*(4*(b+1)) + 2*(4*H*4^γ)) + 6))
    ρ + 3*c*(4*C*(4*(12*b+5+A))^2 + ρ) + 6
  refine ⟨R,?_⟩
  intro δ hδ N
  filter_upwards [h hδ N,hg hδ N] with M hm hgeo
  intro i hi U W θ c J ℓ b H η s X p n a hw hreg hθ hθ' hJ hc' hu L Φ d
    hz hf ht hd hℓ hℓ' hspeed hb hZ hold F
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hℓ'
  obtain ⟨hdiff,hy⟩ := hgeo i hi hf ht hd hℓ hs₁ hspeed
  exact hm i hi hw hreg hθ hθ' hJ hc' hu hz hf ht hd hℓ (by linarith only [hs₁])
    hγ.2.le (by linarith only [hs₂]) hspeed hb hZ hold hdiff hy


end RemovableSingularityLean.Weights
