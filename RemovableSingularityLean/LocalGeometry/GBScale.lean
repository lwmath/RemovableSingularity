/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBTranslate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Control across scales

On scales below the displacement use the absolute derivative bound.
Above the displacement integrate the quadratic cancellation estimate.
-/

public section

namespace RemovableSingularityLean.LocalGeometry.GraphBound

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {x h : E} {t M B b s d ν : ℝ} {a : Fin 3 → ℝ} {w : E → ℝ}

private theorem compare {f g f' g' : ℝ → ℝ}
    (hs : s ≤ d) (hf : ContinuousOn f (Icc s d)) (hg : ContinuousOn g (Icc s d))
    (hf' : ∀ t ∈ Ioo s d, HasDerivAt f (f' t) t)
    (hg' : ∀ t ∈ Ioo s d, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Ioo s d, |f' t| ≤ g' t) : |f d - f s| ≤ g d - g s := by
  have H (F F' : ℝ → ℝ) (hc : ContinuousOn F (Icc s d))
      (hd : ∀ t ∈ Ioo s d, HasDerivAt F (F' t) t) (hn : ∀ t ∈ Ioo s d, 0 ≤ F' t) :
      F s ≤ F d := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := F') (convex_Icc s d) hc ?_ ?_
      (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).hasDerivWithinAt
    · rwa [interior_Icc]
  have h1 := H _ (fun t => g' t - f' t) (hg.sub hf)
    (fun t ht => (hg' t ht).sub (hf' t ht))
    (fun t ht => sub_nonneg.mpr (le_abs_self _ |>.trans (hb t ht)))
  have h2 := H _ (fun t => g' t + f' t) (hg.add hf)
    (fun t ht => (hg' t ht).add (hf' t ht))
    (fun t ht => by linarith [(abs_le.mp (hb t ht)).1])
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem scale_cont (hw : ContDiff ℝ 2 w)
    (hν : 0 < ν) (ha : ∀ z, ν * ‖z‖ ^ 2 ≤ quad a z) (x : E) (i : Fin 2) :
    Continuous (fun t => determinant a * avg (kernel ν a) (partialG w i) x t) :=
  continuous_const.mul (continuous_iff_continuousAt.mpr fun t =>
    (avg_deriv (kernel_cd ν a).continuous (kernel_support hν ha)
      (partialG_cd hw i) x t).continuousAt)

theorem small_scale (hw : ContDiff ℝ 2 w) (i : Fin 2)
    (hν : 0 < ν) (ha : ∀ z, ν * ‖z‖ ^ 2 ≤ quad a z)
    (hdet : ν ^ 2 ≤ determinant a)
    (hs : 0 < s)
    (hb : ∀ z, ‖z‖ ≤ 2 → |moment ν a i z| ≤ B)
    (hm : ∀ t ∈ Ioo 0 s, (∫ z in closedBall (0 : E) 2, |traceH a w (x + t • z)|) ≤ M) :
    |avg (kernel ν a) (partialG w i) x s - avg (kernel ν a) (partialG w i) x 0| ≤
      B * M / ν ^ 2 * s := by
  have H := compare (f' := fun t => avg (moment ν a i) (traceH a w) x t)
    (g := fun t => (B * M) * t) (g' := fun _ => B * M)
    hs.le (scale_cont hw hν ha x i).continuousOn (by fun_prop)
    (fun t ht => elliptic_deriv hw hν ha x ht.1 i)
    (fun t _ => by simpa using (hasDerivAt_id' t).const_mul (B * M))
    (fun t ht => avg_bound (traceH_continuous hw a)
      ((moment_support hν ha i).trans (closedBall_subset_closedBall (by norm_num))) hb (hm t ht))
  rw [← mul_sub, abs_mul, abs_of_pos ((by positivity : 0 < ν ^ 2).trans_le hdet),
    mul_zero, sub_zero] at H
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (ν ^ 2)]
  exact (mul_le_mul_of_nonneg_right hdet (abs_nonneg _)).trans H

theorem large_scale (hw : ContDiff ℝ 2 w) (i : Fin 2)
    (hν : 0 < ν) (ha : ∀ z, ν * ‖z‖ ^ 2 ≤ quad a z)
    (hdet : ν ^ 2 ≤ determinant a)
    (hh : 0 < ‖h‖) (hd : ‖h‖ ≤ d) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hb : ∀ z, ‖z‖ ≤ 2 → ∀ u : E, ‖u‖ ≤ 1 →
      |moment ν a i (z+u) + moment ν a i (z-u) - 2*moment ν a i z| ≤ B * ‖u‖ ^ 2)
    (hm : ∀ t ∈ Ioo ‖h‖ d, (∫ z in closedBall (0 : E) 2, |traceH a w (x + t • z)|) ≤ M) :
    let F := fun t => avg (kernel ν a) (partialG w i) (x+h) t +
      avg (kernel ν a) (partialG w i) (x-h) t - 2 * avg (kernel ν a) (partialG w i) x t
    |F d - F ‖h‖| ≤ B * M / ν ^ 2 * ‖h‖ := by
  intro F
  let G := fun t => avg (moment ν a i) (traceH a w) (x+h) t +
    avg (moment ν a i) (traceH a w) (x-h) t - 2 * avg (moment ν a i) (traceH a w) x t
  let P := B * M * ‖h‖ ^ 2
  have he : (fun t => determinant a * F t) =
      fun t => determinant a * avg (kernel ν a) (partialG w i) (x+h) t +
        determinant a * avg (kernel ν a) (partialG w i) (x-h) t -
        2 * (determinant a * avg (kernel ν a) (partialG w i) x t) := by
    funext t; unfold F; ring
  have hc := scale_cont hw hν ha
  have hD (t) (ht : t ∈ Ioo ‖h‖ d) :
      HasDerivAt (fun t => determinant a * F t) (G t) t := by
    rw [he]
    have h' (y) := elliptic_deriv hw hν ha y (hh.trans ht.1) i
    exact ((h' (x+h)).add (h' (x-h))).sub ((h' x).const_mul 2)
  have hc' : Continuous (fun t => determinant a * F t) := by
    rw [he]
    exact ((hc _ i).add (hc _ i)).sub (continuous_const.mul (hc _ i))
  have H := compare (g := fun t => -P / t) (g' := fun t => P / t^2)
    hd hc'.continuousOn (continuousOn_const.div continuousOn_id
      (fun t ht => (hh.trans_le ht.1).ne')) hD
    (fun t ht => by
      simpa [Pi.div_def] using (hasDerivAt_const t (-P)).div (hasDerivAt_id' t) (hh.trans ht.1).ne')
    (fun t ht => (avg_second (moment_cd ν a i).continuous (traceH_continuous hw a)
      (moment_support hν ha i) (hh.trans ht.1) ht.1.le hb (hm t ht)).trans_eq (by
        unfold P; ring))
  rw [← mul_sub, abs_mul, abs_of_pos ((by positivity : 0 < ν ^ 2).trans_le hdet)] at H
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (ν ^ 2)]
  refine ((mul_le_mul_of_nonneg_right hdet (abs_nonneg _)).trans H).trans ?_
  have h0 := hh.trans_le hd
  have hP : 0 ≤ P := by unfold P; positivity
  have hq : P / ‖h‖ = B * M * ‖h‖ := by unfold P; field_simp
  rw [neg_div, neg_div, hq]
  linarith [div_nonneg hP h0.le]

end RemovableSingularityLean.LocalGeometry.GraphBound
