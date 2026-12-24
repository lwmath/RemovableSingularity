/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interior interpolation for wall graphs

§4. A difference quotient on a smaller disk controls one
derivative at a time. For the last Hölder bound, split at a length
where the difference of the exponents gives the required gain.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

private theorem tube_wall_small_power {a b C ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) : ∃ t : ℝ, 0 < t ∧ t < b ∧ C * t ^ a ≤ ε := by
  have hc : ContinuousAt (fun t : ℝ => C * t ^ a) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr ha.le))
  obtain ⟨s, hs, h⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hb hs)
  refine ⟨t, ht, (lt_min_iff.mp ht').1, ?_⟩
  have hts : dist t 0 < s := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (lt_min_iff.mp ht').2
  have h' := h hts
  rw [Real.zero_rpow ha.ne', mul_zero, Real.dist_eq, sub_zero] at h'
  exact (le_abs_self _).trans h'.le

private theorem tube_wall_diff_step {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r R α C ε : ℝ} (hrR : r < R) (hα : 0 < α) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Plane → Y,
      (∀ x ∈ ball 0 R, DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ δ) →
      (∀ x ∈ ball 0 R, ∀ y ∈ ball 0 R, ‖D f x - D f y‖ ≤ C * dist x y ^ α) →
      ∀ x ∈ ball 0 r, ‖D f x‖ ≤ ε := by
  obtain ⟨t, ht, htr, htε⟩ := tube_wall_small_power (C := C) hα (sub_pos.mpr hrR)
    (half_pos hε)
  refine ⟨ε * t / 4, by positivity, ?_⟩
  intro f hf h x hx
  have hs : closedBall x t ⊆ ball 0 R :=
    closedBall_subset_ball' (by linarith only [htr, mem_ball.mp hx])
  have hx' := mem_closedBall_self (x := x) ht.le
  have hb (z) (hz : z ∈ closedBall x t) : ‖D f z - D f x‖ ≤ ε / 2 :=
    (h z (hs hz) x (hs hx')).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (mem_closedBall.mp hz) hα.le) hC).trans htε)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hε.le ?_
  intro v hv
  let y := x + t • v
  have hy : y - x = t • v := add_sub_cancel_left x _
  have hn : ‖y - x‖ = t := by rw [hy, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le]
  have hy' : y ∈ closedBall x t := by rw [mem_closedBall, dist_eq_norm, hn]
  have hm := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hf z (hs hz)).1) hb hx' hy'
  have he := (norm_le_norm_sub_add (D f x (y - x)) (f y - f x))
  rw [norm_sub_rev (D f x (y - x)), hy, map_smul, norm_smul, Real.norm_of_nonneg ht.le] at he
  rw [hn, hy, map_smul] at hm
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [he, hm, norm_sub_le (f y) (f x), (hf x (hs hx')).2, (hf y (hs hy')).2]

private theorem tube_wall_lower_exponent {r α γ C ε : ℝ} (hr : 0 < r)
    (hg : 0 < γ) (ha : γ < α) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ {d u : ℝ}, 0 ≤ d → u ≤ 2 * η →
      u ≤ C * d ^ α → u ≤ ε * d ^ γ := by
  obtain ⟨t, ht, _, htε⟩ := tube_wall_small_power (C := C) (sub_pos.mpr ha) hr hε
  refine ⟨min ε (ε * t ^ γ / 2), by positivity, min_le_left _ _, ?_⟩
  intro d u hd hu h
  rcases le_total d t with hdt | htd
  · have hb := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hd hdt (sub_nonneg.mpr ha.le)) hC).trans htε
    refine h.trans ?_
    have he := Real.rpow_add_of_nonneg hd (sub_nonneg.mpr ha.le) hg.le
    rw [sub_add_cancel] at he
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hd _)
  have he := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htd hg.le) hε.le
  linarith only [hu, he, min_le_right ε (ε * t ^ γ / 2)]

theorem tube_wall_interpolate {r R α γ C ε : ℝ} (hr : 0 < r) (hrR : r < R)
    (hg : 0 < γ) (ha : γ < α) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : Plane → ℝ,
      (∀ x ∈ ball 0 R, ContDiffAt ℝ 2 g x ∧ |g x| ≤ δ ∧ ‖D (D g) x‖ ≤ C) →
      (∀ x ∈ ball 0 R, ∀ y ∈ ball 0 R, ‖D (D g) x - D (D g) y‖ ≤ C * dist x y ^ α) →
      (∀ x ∈ ball 0 r, |g x| ≤ ε ∧ ‖D g x‖ ≤ ε ∧ ‖D (D g) x‖ ≤ ε) ∧
      (∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, ‖D (D g) x - D (D g) y‖ ≤ ε * dist x y ^ γ) := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  obtain ⟨η, hη, hηε, hγ⟩ := tube_wall_lower_exponent hr hg ha hC hε
  obtain ⟨b, hb, h₂⟩ := tube_wall_diff_step (Y := Plane →L[ℝ] ℝ) hrs (hg.trans ha) hC hη
  obtain ⟨a, ha', h₁⟩ := tube_wall_diff_step (Y := ℝ) hsR (α := 1) zero_lt_one hC
    (lt_min hb hε)
  refine ⟨min a ε, lt_min ha' hε, ?_⟩
  intro g h hα
  have hd (x) (hx : x ∈ ball 0 R) : DifferentiableAt ℝ (D g) x :=
    ((h x hx).1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hD (x) (hx : x ∈ ball 0 s) : ‖D g x‖ ≤ min b ε := by
    refine h₁ g (fun z hz => ⟨(h z hz).1.differentiableAt (by decide), ?_⟩) ?_ x hx
    · rw [Real.norm_eq_abs]
      exact (le_min_iff.mp (h z hz).2.1).1
    intro z hz y hy
    rw [Real.rpow_one, dist_eq_norm]
    exact (convex_ball (0 : Plane) R).norm_image_sub_le_of_norm_fderiv_le hd
      (fun v hv => (h v hv).2.2) hy hz
  have hDR (x) (hx : x ∈ ball 0 r) : ‖D (D g) x‖ ≤ η := by
    have hs : ball (0 : Plane) s ⊆ ball 0 R := ball_subset_ball hsR.le
    exact h₂ (D g) (fun z hz => ⟨hd z (hs hz), (le_min_iff.mp (hD z hz)).1⟩)
      (fun z hz y hy => hα z (hs hz) y (hs hy)) x hx
  have hs : ball (0 : Plane) r ⊆ ball 0 R := ball_subset_ball hrR.le
  constructor
  · intro x hx
    exact ⟨(le_min_iff.mp (h x (hs hx)).2.1).2,
      (le_min_iff.mp (hD x (ball_subset_ball hrs.le hx))).2, (hDR x hx).trans hηε⟩
  intro x hx y hy
  refine hγ dist_nonneg ?_ (hα x (hs hx) y (hs hy))
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hDR x hx) (hDR y hy))

end RemovableSingularityLean.OneSidedCurvature
