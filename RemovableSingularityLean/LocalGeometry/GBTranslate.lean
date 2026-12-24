/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBAverage
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Changing centers and scales

The derivative of the average uses the frozen trace on a ball. A second
difference in the center translates to a second difference on the kernel.
-/

public section

namespace RemovableSingularityLean.LocalGeometry.GraphBound

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {x h : E} {t M B : ℝ} {k g : E → ℝ}

theorem int_bound (hg : Continuous g) (ht : 0 < t)
    (hM : (∫ y in ball x (3*t), |g y|) ≤ M * (3*t)^2) :
    (∫ z in closedBall (0 : E) 2, |g (x + t • z)|) ≤ 9 * M := by
  let f := (ball x (3*t)).indicator (fun y => |g y|)
  have hh : (∫ z, f (x + t • z)) = (t^2)⁻¹ * (∫ y in ball x (3*t), |g y|) := by
    rw [Measure.integral_comp_smul_of_nonneg volume (fun z => f (x + z)) t (hR := ht.le),
      integral_add_left_eq_self, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    unfold f
    rw [integral_indicator measurableSet_ball]
  have hi : Integrable f := by
    exact ((hg.abs.continuousOn.integrableOn_compact (isCompact_closedBall x (3*t))).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hi' : Integrable (fun z => f (x + t • z)) := (hi.comp_add_left x).comp_smul ht.ne'
  have hn : 0 ≤ fun z => f (x + t • z) :=
    fun z => indicator_nonneg (fun _ _ => abs_nonneg _) _
  have he (z) (hz : z ∈ closedBall (0 : E) 2) : |g (x + t • z)| = f (x + t • z) := by
    unfold f
    refine (indicator_of_mem (s := ball x (3*t)) (a := x + t • z) ?_ (fun y => |g y|)).symm
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    nlinarith [mem_closedBall_zero_iff.mp hz]
  rw [setIntegral_congr_fun measurableSet_closedBall he]
  refine (setIntegral_le_integral hi' (Eventually.of_forall hn)).trans ?_
  rw [hh]
  refine (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (t^2)⁻¹)).trans_eq ?_
  field_simp
  ring

theorem avg_bound (hg : Continuous g) (hs : tsupport k ⊆ closedBall (0 : E) 2)
    (hb : ∀ z, ‖z‖ ≤ 2 → |k z| ≤ B)
    (hm : (∫ z in closedBall (0 : E) 2, |g (x + t • z)|) ≤ M) :
    |avg k g x t| ≤ B * M := by
  have hB := (abs_nonneg _).trans (hb 0 (by simp))
  unfold avg
  rw [← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := closedBall (0 : E) 2) (fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport k from fun h => hz (hs h))])]
  have hi := ((hg.comp (by fun_prop : Continuous (fun z => x + t • z))).abs.continuousOn
    |>.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : E) 2))
  refine (norm_integral_le_of_norm_le (hi.const_mul B) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb z (mem_closedBall_zero_iff.mp hz)) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm hB

theorem avg_translate (k g : E → ℝ) (x h : E) (ht : 0 < t) :
    avg k g (x + h) t = avg (fun z => k (z - t⁻¹ • h)) g x t := by
  unfold avg
  rw [← integral_add_right_eq_self (fun z => k (z - t⁻¹ • h) * g (x + t • z)) (t⁻¹ • h)]
  simp only [add_sub_cancel_right, smul_add, smul_inv_smul₀ ht.ne', add_assoc, add_comm]

theorem avg_second (hk : Continuous k) (hg : Continuous g)
    (hs : tsupport k ⊆ closedBall (0 : E) 1) (ht : 0 < t) (hh : ‖h‖ ≤ t)
    (hb : ∀ z, ‖z‖ ≤ 2 → ∀ u : E, ‖u‖ ≤ 1 →
      |k (z + u) + k (z - u) - 2 * k z| ≤ B * ‖u‖ ^ 2)
    (hm : (∫ z in closedBall (0 : E) 2, |g (x + t • z)|) ≤ M) :
    |avg k g (x + h) t + avg k g (x - h) t - 2 * avg k g x t| ≤
      B * (‖h‖ / t)^2 * M := by
  let u := t⁻¹ • h
  have hu : ‖u‖ = ‖h‖ / t := by simp [u, norm_smul, abs_of_pos ht, div_eq_inv_mul]
  have hu' : ‖u‖ ≤ 1 := hu.trans_le ((div_le_one ht).mpr hh)
  have hc : Continuous (fun z => g (x + t • z)) := by fun_prop
  have hs' (z : E) (hz : 2 < ‖z‖) : k (z + u) = 0 ∧ k (z - u) = 0 ∧ k z = 0 := by
    have H (y) (hy : 1 < ‖y‖) : k y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hy.not_ge (mem_closedBall_zero_iff.mp (hs h))
    exact ⟨H _ (by have := norm_sub_le (z+u) u; rw [add_sub_cancel_right] at this; linarith),
      H _ (by have := norm_add_le (z-u) u; rw [sub_add_cancel] at this; linarith),
      H _ (by linarith)⟩
  have hs2 {f : E → ℝ} (hf : ∀ z, 2 < ‖z‖ → f z = 0) : tsupport f ⊆ closedBall (0 : E) 2 := by
    refine closure_minimal ?_ isClosed_closedBall
    exact fun z hz => mem_closedBall_zero_iff.mpr (le_of_not_gt (fun h => hz (hf z h)))
  have hi {f : E → ℝ} (hf : Continuous f) (h0 : ∀ z, 2 < ‖z‖ → f z = 0) :
      Integrable (fun z => f z * g (x + t • z)) :=
    (hf.mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f := f)
        ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hs2 h0)))
  have hp := hi (f := fun z => k (z + u)) (by fun_prop) (fun z hz => (hs' z hz).1)
  have hn := hi (f := fun z => k (z - u)) (by fun_prop) (fun z hz => (hs' z hz).2.1)
  have H := avg_bound (k := fun z => k (z+u) + k (z-u) - 2*k z) hg
    (hs2 (fun z hz => by simp [(hs' z hz).1,(hs' z hz).2.1,(hs' z hz).2.2]))
    (fun z hz => hb z hz u hu') hm
  rw [avg_translate k g x h ht, sub_eq_add_neg x, avg_translate k g x (-h) ht, add_comm]
  simp only [avg, sub_mul, add_mul, mul_assoc, hu] at H
  rw [integral_sub (by exact hp.add hn) (by exact (weighted_integrable hk hs hc).const_mul 2),
    integral_add hp hn, integral_const_mul] at H
  simp only [smul_neg, sub_neg_eq_add, avg, mul_assoc]
  exact H

end RemovableSingularityLean.LocalGeometry.GraphBound
