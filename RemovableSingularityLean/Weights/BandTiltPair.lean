/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTiltSpacing
public import RemovableSingularityLean.LocalGeometry.DTJetSolution

/-!
# Tilted spacing on two actual stationary sheets

§6. Neither sheet has to pass through the center of the
graph disk. Both equations are obtained in the same ambient chart.
-/

public section

namespace RemovableSingularityLean.Weights

open OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_tilt_pair (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {i : Plane →ₗᵢ[ℝ] E3} {a : ℝ} {u v : Plane → ℝ},
    0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    ‖e‖ = 1 → (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) →
    tubeWallUnit T c e a i u → tubeWallUnit T c e a i v →
    |u 0| ≤ 1/16 → |v 0| ≤ 1/16 →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1/12) →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ v z‖ ≤ 1/12) →
    (∀ z ∈ ball 0 1, u z < v z) →
    ∀ {y w : Plane} {τ σ a₀ b ε : ℝ}, y ∈ ball 0 (1/4) → ‖w‖ ≤ ε →
    0 < b → ‖w‖ ^ 2 + b ^ 2 = 1 → |τ| ≤ ε → |σ| ≤ ε →
    (∀ x ∈ closedBall y (ε^2), ‖fderiv ℝ v x‖ ≤ ε) →
    a₀ + τ*b = u (y + τ • w) → a₀ + σ*b = v (y + σ • w) →
    C*ε^2 ≤ 1/8 → τ < σ ∧ |(σ-τ) - (v y-u y)| ≤ 4*(C*ε^2)*(v y-u y) := by
  obtain ⟨l,hl,hsys⟩ := tube_fixed_system he hs hG hk hsub
  obtain ⟨C,hC,hgap⟩ := dt_gap hl (inv_pos.mpr hl)
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨2 + C ^ 2,by positivity,?_⟩
  intro T Ω hT hp hstat hstable c e i a u v ha ha' hball hn hi hu hv hu0 hv0 hdu hdv ho
  obtain ⟨_,hh,hf,hd,hell,h⟩ := hsys hT hp hstat hstable ha ha' hball hn hi
  obtain ⟨hc₁,hd₁,hm₁,he₁⟩ := h u hu hu0 hdu
  obtain ⟨hc₂,hd₂,hm₂,he₂⟩ := h v hv hv0 hdv
  obtain ⟨hg,hl'⟩ := hgap _ hh hf hd hell 0 e (1/2) i u v (by norm_num) (by norm_num)
    hn (fun z => (hi _).mpr ⟨z,rfl⟩) ⟨hc₁,hd₁,hm₁,fun z hz => Or.inl (he₁ z hz)⟩
    ⟨hc₂,hd₂,hm₂,fun z hz => Or.inl (he₂ z hz)⟩ ho
  intro y w τ σ a₀ b ε hy
  exact band_tilt_spacing hc₁ hc₂ ho hC hg
    (hl' y (ball_subset_ball (by norm_num) hy)) hy

end RemovableSingularityLean.Weights
