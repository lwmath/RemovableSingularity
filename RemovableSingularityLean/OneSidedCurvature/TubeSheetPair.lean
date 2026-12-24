/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedSystem
public import RemovableSingularityLean.LocalGeometry.DTJetSolution

/-!
# Ordered solutions for the separation estimate

§2 and §6. Both solutions use the same ambient
scale, graph scale, horizontal frame and chart integrand.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem tube_sheet_pair (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target) :
    ∃ l : ℝ, 0 < l ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {i : Plane →ₗᵢ[ℝ] E3} {a : ℝ} {u v : Plane → ℝ},
    0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    ‖e‖ = 1 → (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) →
    tubeWallUnit T c e a i u → tubeWallUnit T c e a i v →
    u 0 = 0 → v 0 ≤ 1 / 16 →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4)) →
    let F := fun y n => chartIntegrand φ G (c + (2 * a) • y,n)
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) ∧
    (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) ∧
    (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (Function.uncurry F) (x,n)‖ ≤ l⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ l⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ l⁻¹) ∧
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) ∧
    dt_solution F 0 e (1 / 2) i (1 / 4) u ∧ dt_solution F 0 e (1 / 2) i (1 / 4) v ∧
    (∀ z ∈ ball 0 1, u z < v z) := by
  obtain ⟨l,hl,hsys⟩ := tube_fixed_system he hs hG hk hsub
  refine ⟨l,hl,?_⟩
  intro T Ω hT hp hstat hstable c e i a u v ha ha' hball hn hi hu hv hu0 hv0 hb F
  obtain ⟨_,hh,hf,hd,hell,h⟩ := hsys hT hp hstat hstable ha ha' hball hn hi
  have hpos : 0 < v 0 := by
    simpa only [hu0,sub_zero] using (hb 0 (mem_ball_self zero_lt_one)).2.2.1
  obtain ⟨hc₁,hd₁,hm₁,he₁⟩ := h u hu (by simp [hu0]) (fun z hz => (hb z hz).1.trans (by norm_num))
  obtain ⟨hc₂,hd₂,hm₂,he₂⟩ := h v hv (by rw [abs_of_pos hpos]; exact hv0) (fun z hz => (hb z hz).2.1)
  exact ⟨hh,hf,hd,hell,⟨hc₁,hd₁,hm₁,fun z hz => Or.inl (he₁ z hz)⟩,
    ⟨hc₂,hd₂,hm₂,fun z hz => Or.inl (he₂ z hz)⟩,fun z hz => sub_pos.mp (hb z hz).2.2.1⟩

end RemovableSingularityLean.OneSidedCurvature
