/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHMovingAverage
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing increments through a common intermediate point

§2. Average over a disk around the first endpoint. Since
the endpoints are at distance at most b, a disk of radius 2b around
either endpoint contains the entire averaging disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory
open scoped ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F] {H : E → F} {R b : ℝ} {x u : E}

/-- Translate the averaging disk, then use its containment in the larger disk. -/
private theorem nh_moving_translate {f : E → ℝ} (hu : ‖u‖ ≤ b)
    (hc : ContinuousOn f (closedBall 0 (2*b))) (hf : ∀ y, 0 ≤ f y) :
    IntegrableOn (fun z => f (z-u)) (ball 0 b) ∧
    (∫ z in ball 0 b, f (z-u)) ≤ ∫ z in ball 0 (2*b), f z := by
  have ht : ContinuousOn (fun z => f (z-u)) (closedBall 0 b) := by
    refine hc.comp (continuous_id.sub continuous_const).continuousOn ?_
    intro z hz
    rw [mem_closedBall_zero_iff, two_mul]
    exact (norm_sub_le z u).trans (add_le_add (mem_closedBall_zero_iff.mp hz) hu)
  refine ⟨(ht.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall,?_⟩
  have hi : IntegrableOn f (ball 0 (2*b)) :=
    (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hs : ball (-u) b ⊆ ball (0 : E) (2*b) := by
    intro z hz
    rw [mem_ball_zero_iff, two_mul]
    have h := mem_ball.mp hz
    rw [dist_eq_norm, sub_neg_eq_add] at h
    exact (norm_le_norm_sub_add z (-u)).trans_lt (by
      rw [sub_neg_eq_add, norm_neg]
      exact add_lt_add_of_lt_of_le h hu)
  refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ hf) (ae_of_all _ hs))
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_right_eq_self ((ball (-u) b).indicator f) (-u)]
  apply le_of_eq
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have he : z + -u ∈ ball (-u) b ↔ z ∈ ball (0 : E) b := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, mem_ball_zero_iff]
  change (ball 0 b).indicator (fun z => f (z-u)) z = (ball (-u) b).indicator f (z + -u)
  by_cases hz : z ∈ ball (0 : E) b
  · rw [indicator_of_mem hz, indicator_of_mem (he.mpr hz), sub_eq_add_neg]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt he.mp hz)]

/-- Pointwise comparison with averages of fixed translations from each endpoint. -/
theorem nh_moving_point (hb : 0 < b) (hR : R + 2*b < 1)
    (hc : ContinuousOn H (ball 0 1)) (hx : x ∈ ball 0 R)
    (hy : x + u ∈ ball 0 R) (hu : ‖u‖ ≤ b) (n : ℕ) :
    let A := fun y => ∫ z in ball 0 (2*b), ‖H (y+z) - H y‖ ^ n
    ‖H (x+u) - H x‖ ^ n * volume.real (ball (0 : E) b) ≤
      2 ^ (n-1) * (A x + A (x+u)) := by
  intro A
  let G := fun y z => ‖H (y+z) - H y‖ ^ n
  have hG (y) (h : y ∈ ball (0 : E) R) : ContinuousOn (G y) (closedBall 0 (2*b)) :=
    (nh_moving_continuous hR hc n).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨ball_subset_closedBall h,hz⟩)
  have hI : IntegrableOn (G x) (ball 0 (2*b)) :=
    ((hG x hx).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hsub : ball (0 : E) b ⊆ ball 0 (2*b) := ball_subset_ball (by linarith)
  have hx' : (∫ z in ball 0 b, G x z) ≤ A x :=
    setIntegral_mono_set hI (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) _)
      (ae_of_all _ hsub)
  obtain ⟨hi,hy'⟩ := nh_moving_translate hu (hG _ hy) (fun _ => pow_nonneg (norm_nonneg _) _)
  have hp (z) (_ : z ∈ ball (0 : E) b) :
      ‖H (x+u) - H x‖ ^ n ≤ (2:ℝ) ^ (n-1) * (G x z + G (x+u) (z-u)) := by
    unfold G
    rw [show x+u+(z-u) = x+z by abel]
    refine le_trans ?_ (add_pow_le (norm_nonneg _) (norm_nonneg _) n)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
    rw [norm_sub_rev (H (x+z)) (H (x+u)), add_comm ‖H (x+z) - H x‖]
    exact norm_sub_le_norm_sub_add_norm_sub (H (x+u)) (H (x+z)) (H x)
  have h := setIntegral_ge_of_const_le_real (c := ‖H (x+u) - H x‖ ^ n)
    measurableSet_ball measure_ball_ne_top hp
    (((hI.mono_set hsub).add hi).const_mul ((2:ℝ) ^ (n-1)))
  rw [integral_const_mul, integral_add (hI.mono_set hsub) hi] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hx' hy') (by positivity))

end RemovableSingularityLean.LocalGeometry
