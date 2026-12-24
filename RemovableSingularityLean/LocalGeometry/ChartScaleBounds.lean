/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartUniform
public import RemovableSingularityLean.LocalGeometry.ChartHessian
public import RemovableSingularityLean.LocalGeometry.ChartScale

/-!
# Uniform chart constants at every smaller scale

§2. The position rescaling contracts the joint slots, while
the vertical Hessian is unchanged. The bounds hold with one parameter
also for the limiting frozen integrand at scale zero.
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

/-- Contracting only position cannot increase the operator norm of a
joint derivative. -/
theorem norm_iteratedFDeriv_chartScale_le {F : E3 × E3 → ℝ} {x₀ : E3} {t : ℝ}
    {p : E3 × E3} {j : ℕ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hF : ContDiffAt ℝ 3 F (x₀ + t • p.1, p.2)) (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (chartScale F x₀ t) p‖ ≤
      ‖iteratedFDeriv ℝ j F (x₀ + t • p.1, p.2)‖ := by
  have hc : ‖chartScaleLinear t‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, chartScaleLinear_apply, Prod.norm_def, Prod.norm_def, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) ht.2) le_rfl
  rw [iteratedFDeriv_chartScale hF hj]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (by simpa using pow_le_one₀ (n := j) (norm_nonneg _) hc)

/-- Uniform compact-subchart bounds with all centers, scales, positions
and directions quantified after the common ellipticity parameter. -/
theorem chartScale_uniform
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ e.target)
    {b : ℝ} (hb : 0 < b) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l ≤ b ∧
    ∀ x₀ : E3, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : E3, x₀ + t • y ∈ k →
      let F := chartScale (chartIntegrand e G) x₀ t
      (∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 F (y, z)) ∧
      (∀ z : E3, ∀ a : ℝ, F (y, a • z) = |a| * F (y, z)) ∧
      ∀ n : E3, ‖n‖ = 1 →
        (l ≤ F (y, n) ∧ F (y, n) ≤ l⁻¹) ∧
        (2 * ‖iteratedFDeriv ℝ 1 F (y, n)‖ + 3 * ‖iteratedFDeriv ℝ 2 F (y, n)‖ +
          4 * ‖iteratedFDeriv ℝ 3 F (y, n)‖ ≤ l⁻¹) ∧
        ∀ w : E3, ⟪n, w⟫ = 0 →
          l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => F (y, z))) n w w := by
  obtain ⟨l, hl, hl', hlb, hu⟩ := chartIntegrand_uniform he hs hG hk hsub hb
  refine ⟨l, hl, hl', hlb, ?_⟩
  intro x₀ t ht y hy F
  have hc (z : E3) (hz : z ≠ 0) := contDiffAt_chartIntegrand he hs hG (hsub hy) hz
  refine ⟨fun z hz => contDiffAt_chartScale (hc z hz),
    fun z a => chartIntegrand_smul e hG _ z a, ?_⟩
  intro n hn
  have hf := hc n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  obtain ⟨ha, hm, hw⟩ := hu _ hy n hn
  refine ⟨ha, le_trans ?_ hm, ?_⟩
  · have hd (j : ℕ) (hj : j ≤ 3) :=
      norm_iteratedFDeriv_chartScale_le (x₀ := x₀) (p := (y, n)) ht hf hj
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hd 1 (by decide)) (by norm_num))
      (mul_le_mul_of_nonneg_left (hd 2 (by decide)) (by norm_num)))
      (mul_le_mul_of_nonneg_left (hd 3 le_rfl) (by norm_num))
  · intro w ho
    change l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ
      (fun z => chartIntegrand e G (x₀ + t • y, z))) n w w
    rw [chart_vertical_hessian (hf.of_le (by decide))]
    exact hw w ho

end RemovableSingularityLean.LocalGeometry
