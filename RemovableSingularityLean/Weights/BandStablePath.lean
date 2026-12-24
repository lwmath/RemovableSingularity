/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathSheet
public import RemovableSingularityLean.Weights.BandPathMassBound
public import RemovableSingularityLean.Weights.BandShortRec
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stable recursion for the normalized weight on a lifted path

§6. The coefficient error uses the preceding gradient
bound and stable geometry. The differences of the fields at the two
endpoints enter separately.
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

theorem band_stable_path (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {κ : ℝ → ℝ} (hc : ContDiff ℝ 1 κ) (hsup : Function.support κ ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ κ v) (hone : ∫ v, κ v = 1) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 < A ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ {U : Set E3} {W : E3 → ℝ}
      {θ c J ℓ b ρ γ : ℝ} {s : Finset ℝ} {X : ℝ → E3} {p : ℝ → E3 → E3}
      {n : E3 → E3} {a : ℝ → E3 → ℝ},
      (∀ y ∈ countDomain S M δ i, 0 < W y) → bandRegular E3 S (countDomain S M δ i) W →
      0 < θ → θ ≤ 1 → 1 ≤ J → 0 ≤ c →
      let L := δ (i+1)*M
      let Φ := countPhi S W κ θ L J
      let d := relativeCurvatureRadius S (X 0)
      let V := fun t => bandPatchV S W θ (p t) n a (X t)
      let Y := fun t => bandPatchY (p t) a (X t)
      0 < countNormalizer U W Φ c →
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (p t) n s a) →
      (∀ t ∈ I, ∀ j ∈ s, |a j (X t)| ≤ bandIntermediate L) →
      DifferentiableOn ℝ X I → 0 < ℓ → ℓ ≤ 1/2 → γ ≤ 1 →
      (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0)) →
      0 ≤ b → (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ b) →
      6 ≤ ρ → (∀ j ∈ s, d * ‖V 0 j - V 1 j‖ ≤ ρ * ℓ^γ) →
      (∀ j ∈ s, j ≠ 0 → d * ‖Y 0 j - Y 1 j‖ ≤ ρ * ℓ^γ) →
      d * ‖bandZ S W θ (X 0) - bandZ S W θ (X 1)‖ ≤ ρ * ℓ^γ →
      let F := countWeight U W Φ c
      d * ‖bandZ S F ((1-c)*θ) (X 0) - bandZ S F ((1-c)*θ) (X 1)‖ ≤
        (ρ + 3*c*(4*C*(4*(12*b+5+A))^2 + ρ))*ℓ^γ := by
  obtain ⟨C,hC,h⟩ := band_short_rec hc hsup hn hone
  obtain ⟨A,hA,hY⟩ := band_path_sheet hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  have hh := band_neighbors hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  refine ⟨C,A,hC,hA,?_⟩
  intro δ hδ N
  filter_upwards [hY hδ N,band_path_mass_bound hs hh hδ N] with M hy hv
  intro i hi U W θ c J ℓ b ρ γ s X p n a hw hreg hθ hθ' hJ hc' L Φ d V Y
    hz hf ht hd hℓ hℓ' hγ hspeed hb hZ hρ dv dy dw F
  have hr (t) (ht : t ∈ I) := band_path_relative hp hf hd hℓ.le hℓ' hspeed ht
  refine h (X := X) (p := p) (n := n) (a := a) (B := 4*(12*b+5+A))
    hs hp hw hreg hθ hθ' hJ hc' hz hf hd hℓ hℓ' hγ hspeed
    (by linarith only [hb,hA]) ?_ ?_ hρ dv dy dw
  · intro t h₁ j hj
    have H := (hv i hi _ _ _ _ _ (hf t h₁) j hj (ht t h₁ j hj)).2.2 W θ b
      (by rwa [abs_of_pos hθ]) hZ
    refine (mul_le_mul_of_nonneg_right (hr t h₁) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.trans (le_add_of_nonneg_right hA.le)) (by norm_num)
  intro t h₁ j hj hj'
  have H := hy i hi _ _ _ _ _ (hf t h₁) j hj hj' (ht t h₁ j hj)
  refine (mul_le_mul_of_nonneg_right (hr t h₁) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (H.trans (le_add_of_nonneg_left (by positivity))) (by norm_num)


end RemovableSingularityLean.Weights
