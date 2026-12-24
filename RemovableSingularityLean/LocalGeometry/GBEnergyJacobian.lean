/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Cancellation of a compactly supported planar Jacobian

For the interior estimate at §2 we use cutoff times
the first derivatives of a C² function. Move one difference quotient
between the factors before taking the limit to require only C¹ data.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem integral_shift_mul_fderiv {f g : Plane → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) (u v : Plane) :
    (∫ x, f (x + u) * fderiv ℝ g x v) =
      -(∫ x, g (x - u) * fderiv ℝ f x v) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf' hf (by simp)
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hg' hg (by simp)
  have hlip : LipschitzWith 1 (fun y : Plane => y + u) :=
    Isometry.lipschitzWith (isometry_add_right u)
  have h := (hC.comp hlip).integral_lineDeriv_mul_eq
    (μ := volume) hD hg' (-v)
  change (∫ x, lineDeriv ℝ (fun y => f (y + u)) x (-v) * g x) =
    (∫ x, lineDeriv ℝ g x (- -v) * f (x + u)) at h
  have hd : Differentiable ℝ (fun y => f (y + u)) := (hf.differentiable (by simp)).comp
    (differentiable_id.add_const u)
  simp only [neg_neg, hd.differentiableAt.lineDeriv_eq_fderiv,
    (hg.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv, fderiv_comp_add_right,
    map_neg, neg_mul, integral_neg, mul_comm (g _), mul_comm (f _)] at h ⊢
  rw [← h, ← integral_add_right_eq_self (fun x => fderiv ℝ f x v * g (x - u)) u]
  simp only [add_sub_cancel_right]

/-- At first derivative regularity a compactly supported Jacobian still has zero integral. -/
theorem integral_jacobian_zero {f g : Plane → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) (u v : Plane) :
    (∫ x, fderiv ℝ f x u * fderiv ℝ g x v - fderiv ℝ f x v * fderiv ℝ g x u) = 0 := by
  have hc : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : ∀ a : Plane, Integrable (fun x => f (x + a) * fderiv ℝ g x v) volume := fun a =>
    ((hf.continuous.comp (continuous_add_const _)).mul hd).integrable_of_hasCompactSupport
      (hg'.fderiv_apply ℝ v).mul_left
  have hj : ∀ a : Plane, Integrable (fun x => g (x + a) * fderiv ℝ f x v) volume := fun a =>
    ((hg.continuous.comp (continuous_add_const _)).mul hc).integrable_of_hasCompactSupport
      (hf'.fderiv_apply ℝ v).mul_left
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf' hf (by simp)
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hg' hg (by simp)
  have h1 := hC.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul'
    (μ := volume) hf' hd u
  have h2 := hD.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul'
    (μ := volume) hg' hc (-u)
  have he (t : ℝ) :
      (∫ x, (t⁻¹ • (f (x + t • u) - f x)) * fderiv ℝ g x v) =
        -(∫ x, (t⁻¹ • (g (x + t • -u) - g x)) * fderiv ℝ f x v) := by
    have hi0 := hi 0
    have hj0 := hj 0
    have h0 := integral_shift_mul_fderiv hf hg hf' hg' 0 v
    simp only [add_zero, sub_zero] at hi0 hj0 h0
    simp only [smul_eq_mul, mul_assoc, sub_mul, integral_const_mul]
    rw [integral_sub (hi _) hi0, integral_sub (hj _) hj0, h0,
      integral_shift_mul_fderiv hf hg hf' hg' _ v, smul_neg]
    simp only [sub_eq_add_neg, neg_neg]
    ring
  simp_rw [he] at h1
  have h := tendsto_nhds_unique h1 h2.neg
  simp only [(hf.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    (hg.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv, map_neg, neg_mul,
    integral_neg, neg_neg, mul_comm (fderiv ℝ g _ u)] at h
  rw [integral_sub, h, sub_self]
  · exact (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hd).integrable_of_hasCompactSupport
      (hg'.fderiv_apply ℝ v).mul_left
  · exact (hc.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hf'.fderiv_apply ℝ v).mul_right

end RemovableSingularityLean.LocalGeometry
