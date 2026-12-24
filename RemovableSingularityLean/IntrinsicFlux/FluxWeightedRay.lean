/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTrace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted radial divergence on a stopped ray

§5. Differentiate the product with the positive
Jacobi density on the annulus. Absolute continuity suffices for
the squared test. The two endpoints retain their exact weights.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

private theorem flux_weighted_deriv {f a j : ℝ → ℝ} {l t : ℝ}
    (ht : 0 < l+t) (hj : 0 < j t) (hf : DifferentiableAt ℝ f t)
    (ha : DifferentiableAt ℝ a t) (hd : DifferentiableAt ℝ j t) :
    deriv (fun u => (f u * f u) * (a u * j u / (l+u))) t =
      2 * f t * a t / (l+t) * deriv f t * j t +
      f t ^ 2 * a t / (l+t) * (deriv j t / j t - 1 / (l+t)) * j t +
      f t ^ 2 * deriv a t * j t / (l+t) := by
  have h := (hf.hasDerivAt.mul hf.hasDerivAt).mul
    ((ha.hasDerivAt.mul hd.hasDerivAt).div ((hasDerivAt_id' t).const_add l) ht.ne')
  exact h.deriv.trans (by simp only [Pi.mul_apply,Pi.div_apply]; field_simp; ring)

theorem flux_weighted_ray {f a j : ℝ → ℝ} {l T : ℝ} {L : ℝ≥0}
    (hl : 0 < l) (ht : l ≤ T) (hf : LipschitzOnWith L f (Icc l T))
    (ha : ∀ t ∈ Icc l T, ContDiffAt ℝ 1 a t)
    (hj : ∀ t ∈ Icc l T, ContDiffAt ℝ 1 j t ∧ 0 < j t) :
    let v := fun t => 2 * f t * a t / (l+t) * deriv f t * j t +
      f t ^ 2 * a t / (l+t) * (deriv j t / j t - 1 / (l+t)) * j t +
      f t ^ 2 * deriv a t * j t / (l+t)
    IntervalIntegrable v volume l T ∧
      (∫ t in l..T, v t) = f T ^ 2 * (a T * j T / (l+T)) -
        f l ^ 2 * (a l * j l / (l+l)) := by
  intro v
  let b := fun u => a u * j u / (l+u)
  let Y := fun u => (f u * f u) * b u
  have hp (t) (h : t ∈ Icc l T) := add_pos hl (hl.trans_le h.1)
  have hc : ContDiffOn ℝ 1 b (Icc l T) := fun t h =>
    (((ha t h).mul (hj t h).1).div (contDiffAt_const.add contDiffAt_id)
      (hp t h).ne').contDiffWithinAt
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc l T) isCompact_Icc
  have hf' : AbsolutelyContinuousOnInterval f l T :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le ht])
  have hb : AbsolutelyContinuousOnInterval b l T :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rw [uIcc_of_le ht]; exact hK)
  have hY : AbsolutelyContinuousOnInterval Y l T := (hf'.mul hf').mul hb
  have he : deriv Y =ᵐ[volume.restrict (uIoc l T)] v := by
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hf'.ae_differentiableAt]
      with t h hd
    have h' := Ioc_subset_Icc_self h
    exact flux_weighted_deriv (hp t h') (hj t h').2 (hd (by rwa [uIcc_of_le ht]))
      ((ha t h').differentiableAt one_ne_zero) ((hj t h').1.differentiableAt one_ne_zero)
  refine ⟨hY.intervalIntegrable_deriv.congr_ae he,?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict he,hY.integral_deriv_eq_sub]
  simp only [Y,b,sq]


end RemovableSingularityLean.IntrinsicFlux
