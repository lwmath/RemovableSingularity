/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartConnection
public import RemovableSingularityLean.LocalGeometry.ChartCurvatureForms

/-!
# Curvature comparison on compact subcharts

§2. At a point with Euclidean normal `n`, the ambient
second derivative `D` of a parametrization is evaluated on tangent vectors.
The metric form uses the covariant second derivative, adding the connection
term before transport and projection onto the Riemannian unit normal. The
comparison constant is uniform in the point, normal and second derivative.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set
open scoped Bundle ContDiff InnerProductSpace Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3}

private theorem chartLift_isInvertible
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    {y : E3} (hy : y ∈ e.target) : (chartLift e y).IsInvertible := by
  have h := chartLift_bijective he hs hy
  exact ⟨ContinuousLinearEquiv.ofBijective (chartLift e y)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2), rfl⟩

/-- Evaluation on the Riemannian tangent plane, showing the connection
correction and normalization of the transformed normal explicitly. -/
theorem chart_normal_second_form_apply
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    {y : E3} (hy : y ∈ e.target) (n : E3) (D : E3 →L[ℝ] E3 →L[ℝ] E3)
    (u v : (ℝ ∙ chartNormal e y n)ᗮ) :
    let L := chartLift e y
    let x := L.inverse u
    let z := L.inverse v
    normalSecondForm (chartNormal e y n) (transportSecondDerivative L D (chartConnection e y)) u v =
      -(‖chartNormal e y n‖⁻¹ * inner ℝ n (D x z + chartConnection e y x z)) := by
  intro L x z
  rw [normalSecondForm_apply, NormedSpace.normalize, real_inner_smul_left]
  exact congrArg (fun r => -(‖chartNormal e y n‖⁻¹ * r))
    (inner_chartNormal_chartLift he hs hy n (D x z + chartConnection e y x z))

/-- Changing the ambient second derivative by tangential terms leaves
the transported normal form unchanged. -/
theorem chart_normal_second_form_congr
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    {y n : E3} (hy : y ∈ e.target) (hn : ‖n‖ = 1)
    {D D' : E3 →L[ℝ] E3 →L[ℝ] E3} (h : normalSecondForm n D = normalSecondForm n D') :
    let F := fun T => normalSecondForm (chartNormal e y n)
      (transportSecondDerivative (chartLift e y) T (chartConnection e y))
    F D = F D' := by
  intro F
  let L := chartLift e y
  have ht (w : (ℝ ∙ chartNormal e y n)ᗮ) : L.inverse w ∈ (ℝ ∙ n)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      ← inner_chartNormal_chartLift he hs hy, (chartLift_isInvertible he hs hy).self_apply_inverse]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  ext u v
  have hp := congrArg (fun T => T ⟨L.inverse u, ht u⟩ ⟨L.inverse v, ht v⟩) h
  rw [normalSecondForm_apply, normalSecondForm_apply,
    NormedSpace.normalize_eq_self_of_norm_eq_one hn, neg_inj] at hp
  unfold F
  rw [chart_normal_second_form_apply he hs hy, chart_normal_second_form_apply he hs hy,
    inner_add_right, inner_add_right, hp]

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

/-- Uniform two-sided comparison of the operator norms after adding one.
The argument holds for every ambient extension of the coordinate second
derivative since the forms evaluate it only in tangent directions. -/
theorem chart_curvature_bounds
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ e.target) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ k, ∀ n : E3, ‖n‖ = 1 → ∀ D : E3 →L[ℝ] E3 →L[ℝ] E3,
      let E := normalSecondForm n D
      let R := normalSecondForm (chartNormal e y n)
        (transportSecondDerivative (chartLift e y) D (chartConnection e y))
      1 + bilinearFormNorm E ≤ C * (1 + bilinearFormNorm R) ∧
      1 + bilinearFormNorm R ≤ C * (1 + bilinearFormNorm E) := by
  obtain ⟨M₁, h₁, hb⟩ := chart_lift_norm_bounds he hs hk hsub
  obtain ⟨M₂, _, hΓ⟩ := chartConnection_bound he hs hk hsub
  let M := max M₁ M₂
  have hM : 0 ≤ M := zero_le_one.trans (h₁.trans (le_max_left _ _))
  refine ⟨(1 + M) * (1 + M ^ 3), one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right hM) (le_add_of_nonneg_right (pow_nonneg hM _)), ?_⟩
  intro y hy n hn D
  exact normalSecondForm_transport_bounds hM (chartLift_isInvertible he hs (hsub hy))
    (inner_chartNormal_chartLift he hs (hsub hy))
    ((hb y hy).1.trans (le_max_left _ _)) ((hb y hy).2.trans (le_max_left _ _)) hn
    ((hΓ y hy).trans (le_max_right _ _)) D

end RemovableSingularityLean.LocalGeometry
