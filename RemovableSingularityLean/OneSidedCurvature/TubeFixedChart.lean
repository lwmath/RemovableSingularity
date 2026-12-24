/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartScaleBounds
import Mathlib.Tactic.Linarith

/-!
# Common coefficients at both scales of the fixed disk

§6. Use a single ellipticity constant on the compact
subchart, before the center, the radius and the graph are chosen.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem tube_fixed_chart (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target) :
    ∃ l : ℝ, 0 < l ∧
    ∀ c : E3, ∀ ρ ∈ Ioc (0:ℝ) 1, (∀ y ∈ B, c + ρ • y ∈ k) →
    let F := fun y n => chartIntegrand φ G (c + ρ • y,n)
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) ∧
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) ∧
    (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) ∧
    (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (Function.uncurry F) (x,n)‖ ≤ l⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ l⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ l⁻¹) ∧
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) := by
  obtain ⟨l,hl,_,_,hscale⟩ := chartScale_uniform he hs hG hk hsub zero_lt_one
  refine ⟨l,hl,?_⟩
  intro c ρ hρ hc F
  have h (y) (hy : y ∈ B) := hscale c ρ ⟨hρ.1.le,hρ.2⟩ y (hc y hy)
  have hu (x) (hx : x ∈ B) (n : E3) (hn : ‖n‖ = 1) :=
    (h x hx).2.2 n hn
  have hder (x) (hx : x ∈ B) (n : E3) (hn : ‖n‖ = 1) :
      ‖fderiv ℝ (Function.uncurry F) (x,n)‖ ≤ l⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ l⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ l⁻¹ := by
    have H := (hu x hx n hn).2.1
    change 2 * ‖iteratedFDeriv ℝ 1 (Function.uncurry F) (x,n)‖ +
      3 * ‖iteratedFDeriv ℝ 2 (Function.uncurry F) (x,n)‖ +
      4 * ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ l⁻¹ at H
    rw [norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one] at H
    have h₁ := norm_nonneg (fderiv ℝ (Function.uncurry F) (x,n))
    have h₂ := norm_nonneg (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n))
    have h₃ := norm_nonneg (iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n))
    constructor
    · exact by linarith only [H,h₁,h₂,h₃]
    constructor <;> exact by linarith only [H,h₁,h₂,h₃]
  exact ⟨fun y hy n hn => (hu y hy n hn).1.1,fun y hy => (h y hy).2.1,
    fun y hy => (h y hy).1,hder,fun y hy n hn => (hu y hy n hn).2.2⟩

end RemovableSingularityLean.OneSidedCurvature
