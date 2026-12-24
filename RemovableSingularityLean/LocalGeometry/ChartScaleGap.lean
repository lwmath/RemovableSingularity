/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.Frozen.GapLemma
public import RemovableSingularityLean.LocalGeometry.ChartScaleStationary
public import RemovableSingularityLean.LocalGeometry.ChartEllipticity

/-!
# Logarithmic comparison under translation and dilation

§2. A compact subchart gives a single
ellipticity parameter. Choose the gap constants with this parameter
before fixing the center, positive scale, sheets and cutoff.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory Bundle Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {k : Set E3} {ρ : ℝ}

/-- A margin in the original coordinates also suffices at smaller scales. -/
theorem chartScale_ball_subset {x₀ p : E3} {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ball (x₀ + t • p) r ⊆ k) :
    ball p r ⊆ (fun y : E3 => x₀ + t • y) ⁻¹' k := by
  intro y hy
  apply h
  rw [mem_ball, dist_add_left, dist_smul₀, Real.norm_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg ht.2) (mem_ball.mp hy)

/-- A fixed interior margin in the rescaled patch suffices. Both
stationarity assumptions are on the original manifold. Normality,
smallness and the conclusion refer to the rescaled Euclidean graph. -/
theorem exists_chartScale_gap_estimate (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hG : elliptic_integrand G)
    (hk : IsCompact k) (hsub : k ⊆ e.target) (hρ : 0 < ρ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ x₀ : E3, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ (B Ω : Set N) (U : Set E3) (d : E3 → E3),
      let a := fun y : E3 => x₀ + t • y
      let h := fun y => ‖d y‖
      stationary G B Ω → U ⊆ a ⁻¹' (e '' (B ∩ e.source)) →
      (∀ p ∈ U, Ω ∈ 𝓝 (e.symm (a p))) →
      (∀ p ∈ U, ball p (2 * ρ) ⊆ a ⁻¹' k) → ContDiffOn ℝ 1 d U →
      (∀ p ∈ U, ∃ f : E3 → ℝ, defines_surface_at 2 f U p ∧
        ∀ v, fderiv ℝ f p v = 0 → ⟪d p, v⟫ = 0) →
      (∀ x : U, (∀ y ∈ connectedComponent x, h y = 0) ∨ ∀ y ∈ connectedComponent x, 0 < h y) →
      (∀ p ∈ U, ∃ T Λ : Set N, stationary G T Λ ∧
        Λ ∈ 𝓝 (e.symm (a (p + d p))) ∧ ∀ᶠ y in 𝓝[U] p, a (y + d y) ∈ e '' (T ∩ e.source)) →
      (∀ y ∈ U, h y * (1 + gapBaseCurvature U y) + ‖gapBaseGradient U h y‖ ≤ ε) →
      ∀ φ : E3 → ℝ, (∃ J, LipschitzOnWith J φ U) → HasCompactSupport (U.domRestrict φ) →
        let D := fun y => ‖gapBaseGradient U φ y‖ ^ 2 + (1 + gapBaseCurvature U y ^ 2) * φ y ^ 2
        let W := fun y => φ y ^ 2 * ‖gapLogGradient U d y‖ ^ 2
        IntegrableOn D U (surfaceMeasure E3) ∧ IntegrableOn W U (surfaceMeasure E3) ∧
        (∫ y in U, W y ∂surfaceMeasure E3) ≤ C * ∫ y in U, D y ∂surfaceMeasure E3 := by
  obtain ⟨l, hl, hl', _, hb⟩ := chartScale_ellipticity he hG hk hsub zero_lt_one
  obtain ⟨ε, C, hε, hC, hbound⟩ := gaplemma hρ hl hl'
  refine ⟨ε, C, hε, hC, ?_⟩
  intro x₀ t ht B Ω U d a h hB hU hΩ hball hd hn hcomp ht'
  have ha : Continuous a := by
    unfold a
    fun_prop
  have hu := hb x₀ t ⟨ht.1.le, ht.2⟩
  have hnhood (p : E3) (hp : a p ∈ e.target) (Λ : Set N) (hΛ : Λ ∈ 𝓝 (e.symm (a p))) :
      a ⁻¹' (e '' (e.source ∩ Λ)) ∈ 𝓝 p := by
    rw [e.image_source_inter_eq']
    exact ha.continuousAt.preimage_mem_nhds (inter_mem (e.open_target.mem_nhds hp)
      ((e.continuousAt_symm hp).preimage_mem_nhds hΛ))
  refine hbound (chartScale (chartIntegrand e G) x₀ t) (interior (a ⁻¹' k)) isOpen_interior
    (fun y z s => chartIntegrand_smul e hG (a y) z s)
    (fun y hy => (hu y (show y ∈ a ⁻¹' k from interior_subset hy)).1)
    (fun y hy => (hu y (show y ∈ a ⁻¹' k from interior_subset hy)).2.2)
    _ _ U d (chartScale_stationary he hG hB x₀ ht.1) hU ?_
    (fun p hp => interior_maximal (hball p hp) isOpen_ball) hd hn hcomp ?_
  · intro p hp
    exact hnhood p (hsub (hball p hp (mem_ball_self (by positivity)))) Ω (hΩ p hp)
  · intro p hp
    obtain ⟨T, Λ, hT, hΛ, hg⟩ := ht' p hp
    obtain ⟨x, hx, heq⟩ := hg.self_of_nhdsWithin hp
    have hu' : a (p + d p) ∈ e.target := heq ▸ e.map_source hx.2
    exact ⟨_, _, chartScale_stationary he hG hT x₀ ht.1, hnhood _ hu' Λ hΛ, hg⟩

end RemovableSingularityLean.LocalGeometry
