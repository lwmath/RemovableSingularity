/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartScaleBounds
public import RemovableSingularityLean.LocalGeometry.ChartHorizontalBounds

/-!
# The Euclidean horizontal bounds after transport

§1 and §2. Use the same mixed derivative test as in
the foundational definition of ellipticity, restricted to the compact
chart. This includes independent unit directions for all nine terms.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter Manifold MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- Local H1–H3, with one parameter for all scales through scale one
and for the limiting position-independent integrand. -/
theorem chartScale_ellipticity (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ e.target)
    {b : ℝ} (hb : 0 < b) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l ≤ b ∧
    ∀ x₀ : E3, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : E3, x₀ + t • y ∈ k →
      let F := chartScale (chartIntegrand e G) x₀ t
      (∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 F (y, z)) ∧
      (∀ z : E3, ∀ a : ℝ, F (y, a • z) = |a| * F (y, z)) ∧
      ∀ n : E3, ‖n‖ = 1 →
        (l ≤ F (y, n) ∧ F (y, n) ≤ l⁻¹) ∧
        mixed_derivatives_bounded (N := E3) (fun u v => F (u, v)) y n l⁻¹ ∧
        ∀ w : E3, ⟪n, w⟫ = 0 →
          l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => F (y, z))) n w w := by
  obtain ⟨l, hl, hl', hlb, hu⟩ := chartScale_uniform (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG hk hsub hb
  refine ⟨l, hl, hl', hlb, ?_⟩
  intro x₀ t ht y hy F
  obtain ⟨hf, hm, ha⟩ := hu x₀ t ht y hy
  refine ⟨hf, hm, ?_⟩
  intro n hn
  obtain ⟨h₁, h₂, h₃⟩ := ha n hn
  exact ⟨h₁, mixed_derivatives_bounded_of_iteratedFDeriv (F := F)
    (hf n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))) h₂, h₃⟩

end RemovableSingularityLean.LocalGeometry
