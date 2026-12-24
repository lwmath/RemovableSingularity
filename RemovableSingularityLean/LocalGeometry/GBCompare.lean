/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing kernels at neighboring points

The gradient is bounded a priori. A change of frozen operator over the
distance between the centers therefore costs at most that distance.
-/

public section

namespace RemovableSingularityLean.LocalGeometry.GraphBound

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {x h : E} {t M B K s d ν : ℝ} {a : Fin 3 → ℝ} {w k l g : E → ℝ}

theorem int_size (g : E → ℝ)
    (hb : ∀ z : E, ‖z‖ ≤ 2 → |g (x + t • z)| ≤ K) :
    (∫ z in closedBall (0 : E) 2, |g (x + t • z)|) ≤ K * volume.real (closedBall (0 : E) 2) := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun z hz => by
    simpa [Real.norm_eq_abs] using hb z (mem_closedBall_zero_iff.mp hz)

theorem avg_change (hg : Continuous g) (hk : Continuous k) (hl : Continuous l)
    (hks : tsupport k ⊆ closedBall (0 : E) 1) (hls : tsupport l ⊆ closedBall (0 : E) 1)
    (hd : ∀ z, ‖z‖ ≤ 2 → |k z - l z| ≤ B)
    (hb : ∀ z : E, ‖z‖ ≤ 2 → |g (x + t • z)| ≤ K) :
    |(avg k g x t - avg k g x 0) - (avg l g x t - avg l g x 0)| ≤
      B * (2*K * volume.real (closedBall (0 : E) 2)) := by
  let f := fun y => g y - g x
  have hc : Continuous f := hg.sub continuous_const
  have h1 : |g x| ≤ K := by simpa using hb 0 (by simp)
  have he (k : E → ℝ) (hk : Continuous k) (hs : tsupport k ⊆ closedBall (0 : E) 1) :
      avg k g x t - avg k g x 0 = avg k f x t := by
    simp only [avg, f, mul_sub, zero_smul, add_zero]
    rw [integral_sub (by exact weighted_integrable hk hs (by fun_prop))
        (by exact weighted_integrable hk hs continuous_const)]
  rw [he k hk hks, he l hl hls]
  have hs : tsupport (fun z => k z - l z) ⊆ closedBall (0 : E) 2 := by
    refine closure_minimal ?_ isClosed_closedBall
    intro z hz
    by_contra hn
    have hh : z ∉ closedBall (0 : E) 1 :=
      fun h => hn (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) h)
    exact hz (sub_eq_zero.mpr ((image_eq_zero_of_notMem_tsupport
      (show z ∉ tsupport k from fun h => hh (hks h))).trans
        (image_eq_zero_of_notMem_tsupport (show z ∉ tsupport l from fun h => hh (hls h))).symm))
  have hi := int_size (x := x) (t := t) (K := 2*K) f fun z hz =>
    (abs_sub _ _).trans (by linarith [hb z hz])
  have H := avg_bound hc hs hd hi
  have hf : Continuous (fun z => f (x + t • z)) := by fun_prop
  simp only [avg, sub_mul] at H
  rw [integral_sub (weighted_integrable hk hks hf) (weighted_integrable hl hls hf)] at H
  exact H

theorem join_scales {P : E → ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hd : 0 < d) (hh : ‖h‖ ≤ d)
    (hs : ∀ y, dist x y ≤ ‖h‖ → |P y ‖h‖ - P y 0| ≤ M * ‖h‖)
    (hl : |(P (x+h) d + P (x-h) d - 2*P x d) -
      (P (x+h) ‖h‖ + P (x-h) ‖h‖ - 2*P x ‖h‖)| ≤ B * ‖h‖)
    (he : |P (x+h) d + P (x-h) d - 2*P x d| ≤ K * (‖h‖ / d)^2)
    (hk : 0 ≤ K) (hm : ∃ c, b ≤ c ∧ ∀ y, P y 0 = c * g y) :
    |g (x+h) + g (x-h) - 2*g x| ≤ ((4*M+B+K/d)/b) * ‖h‖ := by
  obtain ⟨c,hc,h0⟩ := hm
  have h0' : P (x+h) 0 + P (x-h) 0 - 2*P x 0 = c * (g (x+h) + g (x-h) - 2*g x) := by
    simp only [h0]; ring
  have hu : K * (‖h‖ / d)^2 ≤ K/d*‖h‖ := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity)
      ((div_le_one hd).mpr hh) (by decide)) hk
  have h1 := abs_le.mp (hs (x+h) (by simp))
  have h2 := abs_le.mp (hs (x-h) (by simp))
  have h3 := abs_le.mp (hs x (by simp))
  rw [div_mul_eq_mul_div, le_div_iff₀ hb, mul_comm _ b]
  refine (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (hb.trans_le hc), ← abs_mul, ← h0']
  exact abs_le.mpr ⟨by linarith only [h1,h2,h3,abs_le.mp hl,abs_le.mp (he.trans hu)],
    by linarith only [h1,h2,h3,abs_le.mp hl,abs_le.mp (he.trans hu)]⟩

end RemovableSingularityLean.LocalGeometry.GraphBound
