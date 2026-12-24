/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphNormal
public import RemovableSingularityLean.Weights.BandGraphDisplacement
import RemovableSingularityLean.OneSidedCurvature.TubeFixedSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform displacement estimate on the actual stationary base graph

§6. The coefficient is chosen before the separation.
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

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

theorem band_graph_geometry (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {S Ω : Set E3}, embedded_surface S → proper_in S Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) S Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) S Ω →
    ∀ {c e : E3} {j : Plane →ₗᵢ[ℝ] E3} {b : ℝ} {u : Plane → ℝ},
    0 < b → 2*b ≤ 1 → closedBall c (2*b) ⊆ Ω ∩ k →
    ‖e‖ = 1 → (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) →
    tubeWallUnit S c e b j u → u 0 = 0 →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1/32) →
    ∀ {L : ℝ} {H : Plane → ℝ}, (∀ z ∈ D, DifferentiableAt ℝ H z) →
    nhBound D γ L H → nhBound D γ L (fderiv ℝ H) →
    let F := fun z => H z • NormedSpace.normalize (e - j (gradient u z))
    (∀ z ∈ D, DifferentiableAt ℝ F z) ∧ nhBound D γ (B*L) (fderiv ℝ F) := by
  obtain ⟨l,hl,hsys⟩ := tube_fixed_system (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG hk hsub
  obtain ⟨A,hA,hfield⟩ := nh_field hl (inv_pos.mpr hl)
    (by norm_num : (0:ℝ) < 1 / 2) (by norm_num) hγ.1 hγ.2
  refine ⟨4*(A+A),by positivity,?_⟩
  intro S Ω hs hp hstat hstable c e j b u hb hb' hball he' hj hu hu₀ hdu L H hc hh hd F
  obtain ⟨_,hhom,hf,hU,hell,h⟩ := hsys hs hp hstat hstable hb hb' hball he' hj
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h u hu (by simp [hu₀]) (fun z hz => (hdu z hz).trans (by norm_num))
  obtain ⟨hc',hn,hv,hdn,hdv,_⟩ := hfield _ hhom hf hU hell 0 e (1/2) j u
    (by norm_num) (by norm_num) he' (fun z => (hj _).mpr ⟨z,rfl⟩)
    ⟨h₁,h₂,h₃,fun z hz => Or.inl (h₄ z hz)⟩
  obtain ⟨hd',hN,hN'⟩ := band_graph_normal he' hj hc' hn hv hdn hdv
  rw [show 4*(A+A)*L = 4*L*(A+A) by ring]
  exact band_graph_displacement hc hd' hh hd hN hN'


end RemovableSingularityLean.Weights
