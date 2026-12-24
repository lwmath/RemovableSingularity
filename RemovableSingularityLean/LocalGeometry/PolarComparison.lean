/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Scalar comparison for the polar Jacobi equation

§2. Given the scalar equation along a unit speed ray, an upper
bound on curvature suffices to keep the angular factor positive. Compare
the first nonpositive derivative with the largest preceding derivative.
The identification of the scalar solution with the angular variation is
a separate geometric step.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

variable {K j d : ℝ → ℝ} {C T t : ℝ}

/-- The normalized angular factor equals a derivative at an earlier time. -/
theorem exists_polar_jacobi_slope (hj : j 0 = 0)
    (hj' : ∀ s ∈ Icc 0 T, HasDerivAt j (d s) s) (ht : t ∈ Ioc 0 T) :
    ∃ x ∈ Ioo 0 t, j t / t = d x := by
  have h (s : ℝ) (hs : s ∈ Icc 0 t) := hj' s (Icc_subset_Icc_right ht.2 hs)
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope j d ht.1
    (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (fun s hs => h s (Ioo_subset_Icc_self hs))
  exact ⟨x, hx, by simpa only [hj, sub_zero] using he.symm⟩

/-- Two applications of the mean value theorem express the drop of the
derivative as a product of the curvature and an earlier derivative. -/
theorem exists_polar_jacobi_deriv_sub {a : ℝ} (hj : j 0 = 0)
    (hj' : ∀ s ∈ Icc 0 T, HasDerivAt j (d s) s)
    (hd' : ∀ s ∈ Icc 0 T, HasDerivAt d (-K s * j s) s)
    (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ T) :
    ∃ x ∈ Ioo a t, ∃ y ∈ Ioo 0 x, d a - d t = K x * (x * (t - a)) * d y := by
  have h (s : ℝ) (hs : s ∈ Icc a t) := hd' s (Icc_subset_Icc ha ht hs)
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope d (fun s => -K s * j s) hat
    (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (fun s hs => h s (Ioo_subset_Icc_self hs))
  have hx0 := ha.trans_lt hx.1
  obtain ⟨y, hy, hy'⟩ := exists_polar_jacobi_slope hj hj' ⟨hx0, hx.2.le.trans ht⟩
  refine ⟨x, hx, y, hy, ?_⟩
  rw [← neg_sub, ← (eq_div_iff (sub_pos.mpr hat).ne').mp he,
    (div_eq_iff hx0.ne').mp hy']
  ring

/-- The polar Jacobi derivative stays positive for `C t² < 1`.
No lower bound on curvature is needed. -/
theorem polar_jacobi_deriv_pos (hj : j 0 = 0) (hd : d 0 = 1)
    (hj' : ∀ s ∈ Icc 0 T, HasDerivAt j (d s) s)
    (hd' : ∀ s ∈ Icc 0 T, HasDerivAt d (-K s * j s) s)
    (hC : 0 ≤ C) (hK : ∀ s ∈ Icc 0 T, K s ≤ C)
    (ht : t ∈ Icc 0 T) (hsmall : C * t ^ 2 < 1) : 0 < d t := by
  by_contra! hdt
  have hc : ContinuousOn d (Icc 0 t) := fun s hs =>
    (hd' s (Icc_subset_Icc_right ht.2 hs)).continuousAt.continuousWithinAt
  have hb : IsCompact (Icc 0 t ∩ d ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic) inter_subset_left
  obtain ⟨u, hu⟩ := hb.exists_isLeast ⟨t, right_mem_Icc.mpr ht.1, hdt⟩
  have hu0 : 0 ≤ u := hu.1.1.1
  have hut : u ≤ t := hu.1.1.2
  have hdu : d u ≤ 0 := hu.1.2
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hu0⟩ (hc.mono (Icc_subset_Icc_right hut))
  have hda : 0 < d a :=
    (show 0 < d 0 by rw [hd]; exact one_pos).trans_le (hmax (left_mem_Icc.mpr hu0))
  have hau : a < u := ha.2.lt_of_ne (ne_of_apply_ne d (hdu.trans_lt hda).ne')
  obtain ⟨x, hx, y, hy, he⟩ :=
    exists_polar_jacobi_deriv_sub hj hj' hd' ha.1 hau (hut.trans ht.2)
  have hyu := hy.2.trans hx.2
  have hdy : 0 < d y := lt_of_not_ge fun h =>
    hyu.not_ge (hu.2 ⟨⟨hy.1.le, hyu.le.trans hut⟩, h⟩)
  have hx0 := ha.1.trans hx.1.le
  have hxu : x * (u - a) ≤ t ^ 2 := by
    rw [sq]
    exact mul_le_mul (hx.2.le.trans hut) ((sub_le_self u ha.1).trans hut)
      (sub_nonneg.mpr hau.le) ht.1
  have hprod := mul_le_mul (hK x ⟨hx0, hx.2.le.trans (hut.trans ht.2)⟩) hxu
    (mul_nonneg hx0 (sub_nonneg.mpr hau.le)) hC
  have hdrop : d a - d u < d a := by
    rw [he]
    exact (mul_le_mul hprod (hmax ⟨hy.1.le, hyu.le⟩) hdy.le
      (mul_nonneg hC (sq_nonneg t))).trans_lt (mul_lt_of_lt_one_left hda hsmall)
  exact hdrop.not_ge ((sub_zero _).symm.le.trans (sub_le_sub_left hdu _))

/-- Along each ray, there is no positive zero of the normalized Jacobi
solution in the uniform range `C t² < 1`. -/
theorem polar_jacobi_pos (hj : j 0 = 0) (hd : d 0 = 1)
    (hj' : ∀ s ∈ Icc 0 T, HasDerivAt j (d s) s)
    (hd' : ∀ s ∈ Icc 0 T, HasDerivAt d (-K s * j s) s)
    (hC : 0 ≤ C) (hK : ∀ s ∈ Icc 0 T, K s ≤ C)
    (ht : t ∈ Ioc 0 T) (hsmall : C * t ^ 2 < 1) : 0 < j t := by
  obtain ⟨x, hx, he⟩ := exists_polar_jacobi_slope hj hj' ht
  have hxt := (sq_le_sq₀ hx.1.le ht.1.le).mpr hx.2.le
  have hdx := polar_jacobi_deriv_pos hj hd hj' hd' hC hK
    ⟨hx.1.le, hx.2.le.trans ht.2⟩ ((mul_le_mul_of_nonneg_left hxt hC).trans_lt hsmall)
  rw [(div_eq_iff ht.1.ne').mp he]
  exact mul_pos hdx ht.1

/-- One radius works for every scalar solution with the given curvature
ceiling, up to the endpoint of its own interval of definition. -/
theorem exists_polar_jacobi_pos_radius (C : ℝ) :
    ∃ r > 0, ∀ {K j d : ℝ → ℝ} {T : ℝ}, j 0 = 0 → d 0 = 1 →
      (∀ s ∈ Icc 0 T, HasDerivAt j (d s) s) →
      (∀ s ∈ Icc 0 T, HasDerivAt d (-K s * j s) s) →
      (∀ s ∈ Icc 0 T, K s ≤ C) → ∀ t ∈ Ioc 0 T, t ≤ r → 0 < j t := by
  have hM : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Real.sqrt ((1 / 2) / max 1 C),
    Real.sqrt_pos.mpr (div_pos (half_pos one_pos) hM), ?_⟩
  intro K j d T hj hd hj' hd' hK t ht hr
  refine polar_jacobi_pos hj hd hj' hd' hM.le
    (fun s hs => (hK s hs).trans (le_max_right _ _)) ht ?_
  rw [mul_comm]
  exact ((le_div_iff₀ hM).mp ((Real.le_sqrt' ht.1).mp hr)).trans_lt one_half_lt_one

end RemovableSingularityLean.LocalGeometry
