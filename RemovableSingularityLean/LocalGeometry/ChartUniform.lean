/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartBounds

/-!
# One ellipticity constant on a compact subchart

§2. Bound the Euclidean mixed derivatives by the joint
operator norms. There are two terms of order one, three of order two
and four of order three. This also covers arbitrary permutations of
the position and normal slots.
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

/-- A common parameter for H1, the sum of mixed derivatives in H2
and H3. Joint operator norms allow independent choices of all nine
tuples of unit arguments. The parameter may be reduced below any
prescribed positive bound. -/
theorem chartIntegrand_uniform
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ e.target)
    {b : ℝ} (hb : 0 < b) :
    let F := chartIntegrand e G
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l ≤ b ∧ ∀ x ∈ k, ∀ n : E3, ‖n‖ = 1 →
      (l ≤ F (x, n) ∧ F (x, n) ≤ l⁻¹) ∧
      (2 * ‖iteratedFDeriv ℝ 1 F (x, n)‖ + 3 * ‖iteratedFDeriv ℝ 2 F (x, n)‖ +
        4 * ‖iteratedFDeriv ℝ 3 F (x, n)‖ ≤ l⁻¹) ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) (x, n) (0, w) (0, w) := by
  intro F
  obtain ⟨m, L, hm, hL, h⟩ := chartIntegrand_bounds he hs hG hk hsub
  let l := min (min 1 b) (min m (9 * L)⁻¹)
  have hl : 0 < l := lt_min (lt_min zero_lt_one hb) (lt_min hm (inv_pos.mpr (by positivity)))
  have hm' : l ≤ m := (min_le_right _ _).trans (min_le_left _ _)
  have hL' : 9 * L ≤ l⁻¹ := (le_inv_comm₀ (by positivity) hl).mpr
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨l, hl, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro x hx n hn
  obtain ⟨⟨ha, ha'⟩, ⟨h₁, h₂, h₃⟩, hw⟩ := h x hx n hn
  refine ⟨⟨hm'.trans ha, ha'.trans ((show L ≤ 9 * L by linarith only [hL]).trans hL')⟩,
    le_trans ?_ hL', fun w ho => (mul_le_mul_of_nonneg_right hm' (sq_nonneg _)).trans (hw w ho)⟩
  have hd : ‖iteratedFDeriv ℝ 2 F (x, n)‖ ≤ L := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    exact h₂
  rw [norm_iteratedFDeriv_one]
  unfold F at *
  linarith only [h₁, hd, h₃]

end RemovableSingularityLean.LocalGeometry
