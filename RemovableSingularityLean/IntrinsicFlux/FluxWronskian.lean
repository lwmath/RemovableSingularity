/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wronskian comparison on a Jacobi segment

§5. Compare the Jacobi field with the affine function
vanishing at the initial time. Adding a quadratic correction makes
the signed Wronskian nondecreasing for either curvature bound.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set

variable {a T H : ℝ} {K j m : ℝ → ℝ}

private theorem flux_w_signed {c : ℝ} (ha : a ≤ T) (hH : 0 ≤ H)
    (hj : ∀ t ∈ Icc a T, HasDerivAt j (m t) t)
    (hm : ∀ t ∈ Icc a T, HasDerivAt m (-K t * j t) t)
    (hp : ∀ t ∈ Icc a T, 0 ≤ j t) (hp' : ∀ t ∈ Icc a T, 0 ≤ m t)
    (hk : ∀ t ∈ Icc a T, c * K t ≤ H) (h0 : c * j a ≤ 0) :
    0 ≤ H * (T - a) ^ 2 * j T + c * ((T - a) * m T - j T) := by
  let W := fun t => H * (t - a) ^ 2 * j t + c * ((t - a) * m t - j t)
  let W' := fun t => (2 * H - c * K t) * (t - a) * j t + H * (t - a) ^ 2 * m t
  have hd (t) (ht : t ∈ Icc a T) : HasDerivAt W (W' t) t := by
    have h := (hasDerivAt_id' t).sub_const a
    refine ((((h.fun_pow 2).const_mul H).mul (hj t ht)).add
      (((h.mul (hm t ht)).sub (hj t ht)).const_mul c)).congr_deriv ?_
    unfold W'
    ring
  have hn (t) (ht : t ∈ Icc a T) : 0 ≤ W' t :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith only [hk t ht, hH])
      (sub_nonneg.mpr ht.1)) (hp t ht)) (mul_nonneg (mul_nonneg hH (sq_nonneg _)) (hp' t ht))
  have hmono : MonotoneOn W (Icc a T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := W') (convex_Icc a T)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hn t (interior_subset ht))
  have hw : 0 ≤ W a := by simpa [W] using h0
  exact hw.trans (hmono (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha)

theorem flux_w_upper (ha : a ≤ T) (hH : 0 ≤ H)
    (hj : ∀ t ∈ Icc a T, HasDerivAt j (m t) t)
    (hm : ∀ t ∈ Icc a T, HasDerivAt m (-K t * j t) t)
    (hp : ∀ t ∈ Icc a T, 0 ≤ j t) (hp' : ∀ t ∈ Icc a T, 0 ≤ m t)
    (hk : ∀ t ∈ Icc a T, -H ≤ K t) :
    (T - a) * m T - j T ≤ H * (T - a) ^ 2 * j T := by
  have h := flux_w_signed (c := -1) ha hH hj hm hp hp'
    (fun t ht => by linarith only [hk t ht])
    (by linarith only [hp a (left_mem_Icc.mpr ha)])
  linarith only [h]

theorem flux_w_lower (ha : a ≤ T) (hH : 0 ≤ H)
    (hj : ∀ t ∈ Icc a T, HasDerivAt j (m t) t)
    (hm : ∀ t ∈ Icc a T, HasDerivAt m (-K t * j t) t)
    (hp : ∀ t ∈ Icc a T, 0 ≤ j t) (hp' : ∀ t ∈ Icc a T, 0 ≤ m t)
    (hk : ∀ t ∈ Icc a T, K t ≤ H) (h0 : j a = 0) :
    -(H * (T - a) ^ 2 * j T) ≤ (T - a) * m T - j T := by
  have h := flux_w_signed (c := 1) ha hH hj hm hp hp'
    (fun t ht => by rw [one_mul]; exact hk t ht) (by rw [h0, mul_zero])
  linarith only [h]

end RemovableSingularityLean.IntrinsicFlux
