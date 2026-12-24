/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Compactly supported scalar commutator

§2. Apply a difference quotient on each side before
integrating by parts, requiring only C¹ fields. This is the scalar
cancellation used by the planar graph estimate as well.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem jo_integral_shift {f g : Plane → ℝ}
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
private theorem jo_scalar_commute {f g : Plane → ℝ}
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
    have h0 := jo_integral_shift hf hg hf' hg' 0 v
    simp only [add_zero, sub_zero] at hi0 hj0 h0
    simp only [smul_eq_mul, mul_assoc, sub_mul, integral_const_mul]
    rw [integral_sub (hi _) hi0, integral_sub (hj _) hj0, h0,
      jo_integral_shift hf hg hf' hg' _ v, smul_neg]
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

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
open InnerProductSpace
open scoped RealInnerProductSpace

/-- Cancellation for a compactly supported C¹ covector field paired
with a compactly supported C¹ vector field on the coordinate plane. -/
theorem jo_global_commute {U : Plane → Space →L[ℝ] ℝ} {N : Plane → Space}
    (hu : ContDiff ℝ 1 U) (hn : ContDiff ℝ 1 N) (hs : HasCompactSupport U)
    (ht : HasCompactSupport N) (i j : Plane) :
    (∫ x, D U x j (D N x i) - D U x i (D N x j)) = 0 := by
  let f := fun k x => U x (b k)
  let g := fun k x => ⟪b k, N x⟫
  have hf (k) : ContDiff ℝ 1 (f k) := hu.clm_apply contDiff_const
  have hg (k) : ContDiff ℝ 1 (g k) := contDiff_const.inner ℝ hn
  have hf' (k) : HasCompactSupport (f k) := by
    refine hs.of_isClosed_subset (isClosed_tsupport _) ?_
    exact tsupport_comp_subset (g := fun a : Space →L[ℝ] ℝ => a (b k)) rfl U
  have hg' (k) : HasCompactSupport (g k) := by
    refine ht.of_isClosed_subset (isClosed_tsupport _) ?_
    exact tsupport_comp_subset (g := fun a : Space => ⟪b k, a⟫) (inner_zero_right _) N
  have hd (x : Plane) (u v : Plane) :
      D U x u (D N x v) = ∑ k, D (f k) x u * D (g k) x v := by
    conv_lhs => rw [← (b).sum_repr' (D N x v), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h₁ := (hu.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (b k) x)
    have h₂ := (toDual ℝ Space (b k)).hasFDerivAt.comp x
      (hn.differentiable one_ne_zero x).hasFDerivAt
    rw [show D (f k) x = _ from h₁.fderiv, show D (g k) x = _ from h₂.fderiv,
      map_smul, smul_eq_mul, mul_comm]
    simp [ContinuousLinearMap.comp_apply, toDual_apply_apply]
  have hi (k : Fin 3) (u v : Plane) : Integrable (fun x => D (f k) x u * D (g k) x v) := by
    refine (((hf k).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.mul
      (((hg k).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport ?_
    exact ((hf' k).fderiv_apply ℝ u).mul_right
  simp only [hd, ← Finset.sum_sub_distrib]
  have hh (k) : Integrable (fun x => D (f k) x j * D (g k) x i -
      D (f k) x i * D (g k) x j) := (hi k j i).sub (hi k i j)
  rw [integral_finsetSum _ (fun k _ => hh k)]
  exact Finset.sum_eq_zero fun k _ => jo_scalar_commute (hf k) (hg k) (hf' k) (hg' k) j i

end RemovableSingularityLean.LocalGeometry
