/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic error in the polar Jacobi factor

§2. On a ray where the absolute curvature is bounded
in the chosen units, estimate the derivative first and then the ratio
`j(t) / t`. The two-sided curvature bound here is separate from the
one-sided bound used to exclude zeros.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

variable {K j d : ℝ → ℝ} {C T t : ℝ}

/-- The Jacobi derivative deviates from its initial value by at most
`2 C t²` when `|K| ≤ C` and `C t² ≤ 1/2`. -/
theorem abs_polar_jacobi_deriv_sub_one_le (hj : j 0 = 0) (hd : d 0 = 1)
    (hj' : ∀ s ∈ Icc 0 T, HasDerivAt j (d s) s)
    (hd' : ∀ s ∈ Icc 0 T, HasDerivAt d (-K s * j s) s)
    (hK : ∀ s ∈ Icc 0 T, |K s| ≤ C)
    (ht : t ∈ Icc 0 T) (hsmall : C * t ^ 2 ≤ 1 / 2) :
    |d t - 1| ≤ 2 * C * t ^ 2 := by
  have hc : ContinuousOn d (Icc 0 t) := fun s hs =>
    (hd' s (Icc_subset_Icc_right ht.2 hs)).continuousAt.continuousWithinAt
  obtain ⟨a, ha, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t, right_mem_Icc.mpr ht.1⟩ hc.abs
  have hC := (abs_nonneg _).trans (hK t ht)
  have hCt := mul_nonneg hC (sq_nonneg t)
  have hbound (s : ℝ) (hs : s ∈ Icc 0 t) : |d s - 1| ≤ C * t ^ 2 * |d a| := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hd, sub_self, abs_zero]
      exact mul_nonneg hCt (abs_nonneg _)
    obtain ⟨x, hx, y, hy, he⟩ :=
      exists_polar_jacobi_deriv_sub hj hj' hd' le_rfl h (hs.2.trans ht.2)
    have hxt := hx.2.le.trans hs.2
    have hxs : x * s ≤ t ^ 2 := by
      rw [sq]
      exact mul_le_mul hxt hs.2 hs.1 ht.1
    have hxs0 := mul_nonneg hx.1.le hs.1
    rw [abs_sub_comm, ← hd, he, sub_zero, abs_mul, abs_mul, abs_of_nonneg hxs0]
    exact mul_le_mul (mul_le_mul (hK x ⟨hx.1.le, hxt.trans ht.2⟩) hxs hxs0 hC)
      (hmax ⟨hy.1.le, hy.2.le.trans hxt⟩) (abs_nonneg _) hCt
  have hmax_le : |d a| ≤ 2 := by
    have h := (abs_sub_abs_le_abs_sub (d a) 1).trans ((hbound a ha).trans
      (mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)))
    rw [abs_one] at h
    linarith only [h]
  calc
    |d t - 1| ≤ C * t ^ 2 * |d a| := hbound t (right_mem_Icc.mpr ht.1)
    _ ≤ C * t ^ 2 * 2 := mul_le_mul_of_nonneg_left hmax_le hCt
    _ = 2 * C * t ^ 2 := by ring

/-- Uniform quadratic error of the normalized angular factor on a ray.
The ratio is taken only at strictly positive arclength. -/
theorem abs_polar_jacobi_div_sub_one_le (hj : j 0 = 0) (hd : d 0 = 1)
    (hj' : ∀ s ∈ Icc 0 T, HasDerivAt j (d s) s)
    (hd' : ∀ s ∈ Icc 0 T, HasDerivAt d (-K s * j s) s)
    (hK : ∀ s ∈ Icc 0 T, |K s| ≤ C)
    (ht : t ∈ Ioc 0 T) (hsmall : C * t ^ 2 ≤ 1 / 2) :
    |j t / t - 1| ≤ 2 * C * t ^ 2 := by
  obtain ⟨x, hx, he⟩ := exists_polar_jacobi_slope hj hj' ht
  have hC := (abs_nonneg _).trans (hK t ⟨ht.1.le, ht.2⟩)
  have hxt := (sq_le_sq₀ hx.1.le ht.1.le).mpr hx.2.le
  rw [he]
  exact (abs_polar_jacobi_deriv_sub_one_le hj hd hj' hd' hK
    ⟨hx.1.le, hx.2.le.trans ht.2⟩ ((mul_le_mul_of_nonneg_left hxt hC).trans hsmall)).trans
      (mul_le_mul_of_nonneg_left hxt (mul_nonneg zero_le_two hC))

end RemovableSingularityLean.LocalGeometry
