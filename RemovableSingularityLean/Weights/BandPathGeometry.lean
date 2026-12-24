/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathLifts
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform geometric input for the Hölder induction on the enlarged list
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

local notation "I" => Set.Icc (0:ℝ) 1

theorem band_path_geometry (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ {X : ℝ → E3} {p : ℝ → E3 → E3}
      {n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {ℓ : ℝ},
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (p t) n s a) →
      (∀ t ∈ I, ∀ j ∈ s, |a j (X t)| ≤ bandIntermediate (δ (i+1)*M)) →
      DifferentiableOn ℝ X I → 0 < ℓ → ℓ ≤ 1/524288 →
      (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0)) →
      let f := fun t j => bandHit (p t) (n ∘ p t) (fun k => a k ∘ p t) j
      let Y := fun t => bandPatchY (p t) a (X t)
      (∀ j ∈ s, ‖fderiv ℝ (f 0 j) (X 0) - fderiv ℝ (f 1 j) (X 1)‖ ≤ D * ℓ^γ) ∧
      ∀ j ∈ s, j ≠ 0 → relativeCurvatureRadius S (X 0) * ‖Y 0 j - Y 1 j‖ ≤ D * ℓ^γ := by
  obtain ⟨C,L,hC,hL,hl⟩ := band_path_lifts hN hW he hG htarget hk hsub hfin hball
    hs hp hstat hstable hγ
  obtain ⟨A,hA,hgeo⟩ := band_graph_geometry he hG hk (hsub.trans htarget) hγ
  have hh := band_neighbors hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  let R := 4+A*L*(16384^γ+4)
  let T := 16384*(2*(2+4*(C*L))*(C*L))*(16384^γ+5)
  have hR : 4 ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨max R T,(by norm_num : (0:ℝ) < 4).trans_le (hR.trans (le_max_left _ _)),?_⟩
  intro δ hδ N
  filter_upwards [hl hδ N,band_path_mass_bound hs hh hδ N] with M hm hb
  intro i hi X p n s a ℓ hf ht hd hℓ hu hv f Y
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  have h₁ : ℓ ≤ 1 := by linarith only [hu]
  obtain ⟨hp₀,hp₁,hdif⟩ := band_path_projection hs hp hf hd hℓ.le (by linarith only [hu]) hv
  have hX : MapsTo X I S := fun u h => (hf u h).1.1.1
  have hxy := (band_path_radii hp hX hd hℓ.le (by linarith only [hu]) hv o).1
  have H (j) (hj : j ∈ s) (hj' : j ≠ 0) :
      ‖fderiv ℝ (f 0 j) (X 0) - fderiv ℝ (f 1 j) (X 1)‖ ≤ R*ℓ^γ ∧
      relativeCurvatureRadius S (X 0) * ‖Y 0 j - Y 1 j‖ ≤ T*ℓ^γ := by
    obtain ⟨hb₀,hb₁,hb₂,e,t,heq,hlift⟩ := hm i hi _ _ _ _ _ (hf 0 z) j hj hj' (ht 0 z j hj)
    obtain ⟨hr,ht'⟩ := band_path_inside hs hf hd hℓ hu hv hj
      (fun r h => (hb i hi _ _ _ _ _ (hf r h) j hj (ht r h j hj)).2.1)
    have hcap : cappedRadius S (‖X 0‖ / 100) (X 0) =
        16384 * (cappedRadius S (‖X 0‖ / 100) (X 0) / 16384) := by ring
    exact band_graph_tube hs hb₀ hcap hγ hℓ h₁ (by rw [← hcap]; exact hxy)
      (hf 0 z) (hf 1 o) hj heq hr ht' hC hL hA hlift
      (fun h₀ h₁ h₂ h₃ h₄ => hgeo hs hp hstat hstable hb₀ hb₁ hb₂ h₀ h₁ h₂ h₃ h₄)
      hp₀ hp₁ hdif
  constructor
  · intro j hj
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left R T) (by positivity))
    by_cases hj' : j = 0
    · subst j
      unfold f
      rw [band_path_center (hf 0 z),band_path_center (hf 1 o)]
      have hpow : ℓ ≤ ℓ^γ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hℓ h₁ hγ.2.le
      exact hdif.trans (mul_le_mul hR hpow hℓ.le (by unfold R; positivity))
    exact (H j hj hj').1
  exact fun j hj hj' => (H j hj hj').2.trans
    (mul_le_mul_of_nonneg_right (le_max_right R T) (by positivity))


end RemovableSingularityLean.Weights
