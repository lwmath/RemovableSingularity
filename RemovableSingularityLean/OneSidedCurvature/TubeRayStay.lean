/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Curvature contribution along a ray staying below the height cutoff

§4. Integrate the Jacobi equation between the quarter
level and the maximum. The bound on the Jacobi factor and the small
radius allow the constant curvature error to consume at most one
quarter of that maximum.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory

theorem tube_ray_stay {d K j : ℝ → ℝ} {a b s L C : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ s) (hL : 0 < L) (hC : 0 ≤ C)
    (hsmall : C * s ^ 2 ≤ 1 / 4) (hda : d a = L / 4) (hdb : d b = L)
    (hd : ∀ u ∈ Icc a b, HasDerivAt d (-K u * j u) u)
    (hk : ContinuousOn K (Icc a b)) (hj : ContinuousOn j (Icc a b))
    (hu : ∀ u ∈ Icc a b, j u ≤ L * u) :
    L / 2 ≤ ∫ u in Ioc a b, (-K u - C) * j u := by
  have hi : IntervalIntegrable (fun u => -K u * j u) volume a b :=
    (hk.neg.mul hj).intervalIntegrable_of_Icc hab
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := d)
    (fun u hu => hd u (by rwa [uIcc_of_le hab] at hu)) hi
  have hc : IntervalIntegrable (fun u => C * j u) volume a b :=
    (continuousOn_const.mul hj).intervalIntegrable_of_Icc hab
  have hbound : (∫ u in a..b, C * j u) ≤ L / 4 := by
    refine (intervalIntegral.integral_mono_on hab hc (g := fun _ => C * (L * s))
      (continuous_const.intervalIntegrable _ _) ?_).trans ?_
    · intro u h
      exact mul_le_mul_of_nonneg_left ((hu u h).trans
        (mul_le_mul_of_nonneg_left (h.2.trans hb) hL.le)) hC
    rw [intervalIntegral.integral_const,smul_eq_mul]
    have hs := ha.trans (hab.trans hb)
    refine (mul_le_mul_of_nonneg_right ((sub_le_self b ha).trans hb)
      (mul_nonneg hC (mul_nonneg hL.le hs))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hsmall hL.le]
  rw [← intervalIntegral.integral_of_le hab]
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hi hc,he,hdb,hda]
  linarith only [hbound]

end RemovableSingularityLean.OneSidedCurvature
