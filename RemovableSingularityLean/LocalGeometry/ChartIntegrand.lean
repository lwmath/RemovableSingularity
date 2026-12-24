/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# The anisotropic integrand in a smooth chart

§2. The chart differential identifies the Euclidean model
with each tangent space. Its Gram operator represents the Riemannian metric, so
the inverse metric raises the normal covector before lifting it to the manifold.
The determinant factor is independent of any choice of orientation.
-/

public section

open scoped Bundle ContDiff Manifold
open Bundle

noncomputable section

namespace RemovableSingularityLean.LocalGeometry

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]

/-- Differential of the inverse chart, from coordinates to the tangent space. -/
@[expose] def chartLift (e : OpenPartialHomeomorph N E3) (y : E3) :
    E3 →L[ℝ] TangentSpace I₃ (e.symm y) :=
  mfderiv I₃ I₃ e.symm y

theorem chartLift_bijective {e : OpenPartialHomeomorph N E3} (he : ContMDiffOn I₃ I₃ ∞ e e.source)
    (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target) {y : E3} (hy : y ∈ e.target) :
    Function.Bijective (chartLift e y) := by
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨he.mdifferentiableOn (by simp), hs.mdifferentiableOn (by simp)⟩
  exact hd.symm.mfderiv_bijective hy

variable [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

/-- The pullback metric as a Euclidean endomorphism. -/
@[expose] def chartMetric (e : OpenPartialHomeomorph N E3) (y : E3) : E3 →L[ℝ] E3 :=
  (chartLift e y).adjoint ∘L chartLift e y

/-- Send a Euclidean normal to its Riemannian representative before normalization. -/
@[expose] def chartNormal (e : OpenPartialHomeomorph N E3) (y : E3) :
    E3 →L[ℝ] TangentSpace I₃ (e.symm y) :=
  chartLift e y ∘L (chartMetric e y).inverse

/-- Volume factor of the inverse chart, equal to the square root of the metric determinant. -/
@[expose] def chartWeight (e : OpenPartialHomeomorph N E3) (y : E3) : ℝ :=
  (chartLift e y).toLinearMap.normDet

/-- The integrand in Euclidean coordinates, with its geometric meaning on the chart target. -/
@[expose] def chartIntegrand (e : OpenPartialHomeomorph N E3)
    (G : (x : N) → TangentSpace I₃ x → ℝ) (p : E3 × E3) : ℝ :=
  chartWeight e p.1 * G (e.symm p.1) (chartNormal e p.1 p.2)

variable (e : OpenPartialHomeomorph N E3) {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem chartIntegrand_smul
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
    (hG : elliptic_integrand G) (y z : E3) (t : ℝ) :
    chartIntegrand e G (y, t • z) = |t| * chartIntegrand e G (y, z) := by
  simp only [chartIntegrand, map_smul, hG.1, mul_left_comm (chartWeight e y)]

theorem inner_chartMetric (y u v : E3) :
    inner ℝ (chartMetric e y u) v = inner ℝ (chartLift e y u) (chartLift e y v) :=
  (chartLift e y).adjoint_inner_left v (chartLift e y u)

theorem chartWeight_sq (y : E3) : chartWeight e y ^ 2 = (chartMetric e y).det :=
  (chartLift e y).normDet_sq

theorem chartWeight_eq_sqrt_det (y : E3) : chartWeight e y = √(chartMetric e y).det := by
  have h : 0 ≤ chartWeight e y := LinearMap.normDet_nonneg _
  rw [← chartWeight_sq, Real.sqrt_sq h]

variable {e} (he : ContMDiffOn I₃ I₃ ∞ e e.source)
  (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target) {y : E3} (hy : y ∈ e.target)

include he hs hy

omit [IsManifold I₃ ∞ N] in
theorem chartWeight_pos : 0 < chartWeight e y := by
  refine lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm ?_)
  intro h
  exact LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h
    (LinearMap.ker_eq_bot.mpr (chartLift_bijective he hs hy).1)

theorem chartMetric_isInvertible : (chartMetric e y).IsInvertible := by
  have hk : (chartMetric e y).toLinearMap.ker = ⊥ :=
    (chartLift e y).ker_adjoint_comp_self.trans
      (LinearMap.ker_eq_bot.mpr (chartLift_bijective he hs hy).1)
  have hr := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective (chartMetric e y) hk hr, rfl⟩

theorem chartNormal_bijective : Function.Bijective (chartNormal e y) := by
  have h := chartMetric_isInvertible he hs hy
  exact (chartLift_bijective he hs hy).comp
    ⟨Function.LeftInverse.injective h.self_apply_inverse,
      Function.RightInverse.surjective h.inverse_apply_self⟩

/-- The transformed normal has exactly the required pairing with every lifted vector. -/
theorem inner_chartNormal_chartLift (z v : E3) :
    inner ℝ (chartNormal e y z) (chartLift e y v) = inner ℝ z v := by
  rw [chartNormal, ContinuousLinearMap.comp_apply, ← inner_chartMetric,
    (chartMetric_isInvertible he hs hy).self_apply_inverse]

end RemovableSingularityLean.LocalGeometry
