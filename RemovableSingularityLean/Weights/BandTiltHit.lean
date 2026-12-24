/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCommonList
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tilted line meets every sheet

§6. For a unit direction the distance to the hit is at most twice
the separation along the vertical line. Uniqueness holds throughout
the chart, including the graph carrying the central point.
-/

public section

namespace RemovableSingularityLean.Weights

open Metric Set OneSidedCurvature LocalGeometry RemovalCriteria Filter
open scoped RealInnerProductSpace Topology ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "D" => fderiv ℝ

variable {S : Set E3} {c e : E3} {a : ℝ} {i j : Plane →ₗᵢ[ℝ] E3}

theorem band_tilt_hit {v : Plane → ℝ} {y w : Plane} {b q : ℝ}
    (hv : ∀ z ∈ ball 0 1, ContDiffAt ℝ 2 v z)
    (hd : ∀ z ∈ ball 0 1, ‖D v z‖ ≤ 1/12)
    (hy : y ∈ ball 0 (1/4)) (hw : ‖w‖ ≤ 1) (hb : 3/4 ≤ b)
    (hq : |v y - q| ≤ 1/4) :
    ∃ t : ℝ, |t| ≤ 2 * |v y - q| ∧ y + t • w ∈ ball 0 1 ∧
      q + t*b = v (y + t • w) ∧
      ∀ s : ℝ, y + s • w ∈ ball 0 1 → q + s*b = v (y + s • w) → s = t := by
  let R := 2 * |v y - q|
  let g := fun t : ℝ => y + t • w
  let f := fun t : ℝ => q + t*b - v (g t)
  have hr : 0 ≤ R := by unfold R; positivity
  have hr' : R ≤ 1/2 := by unfold R;linarith
  have hi : -R ≤ R := neg_le_self hr
  have hm (t) (ht : t ∈ Icc (-R) R) : g t ∈ ball (0:Plane) 1 := by
    refine mem_ball_zero_iff.mpr ((norm_add_le y (t • w)).trans_lt ?_)
    rw [norm_smul,Real.norm_eq_abs]
    have h := (mul_le_of_le_one_right (abs_nonneg t) hw).trans (abs_le.mpr ht)
    linarith only [mem_ball_zero_iff.mp hy,h,hr']
  have hf : ContinuousOn f (Icc (-R) R) := by
    have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have hc : ContinuousOn v (ball 0 1) := fun z hz => (hv z hz).continuousAt.continuousWithinAt
    exact (continuous_const.add (continuous_id.mul continuous_const)).continuousOn.sub
      (hc.comp hg.continuousOn hm)
  have hdiff {s t : ℝ} (hs : g s ∈ ball 0 1) (ht : g t ∈ ball 0 1) :
      |v (g t) - v (g s)| ≤ 1/12 * |t-s| := by
    have h := (convex_ball (0:Plane) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hv z hz).differentiableAt (by decide)) hd hs ht
    simp only [Real.norm_eq_abs,g,add_sub_add_left_eq_sub,← sub_smul,norm_smul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hw)
      (by norm_num))
  have hz : g 0 ∈ ball 0 1 := hm 0 ⟨neg_nonpos.mpr hr,hr⟩
  have hx := (abs_le.mp (hdiff hz (hm _ (left_mem_Icc.mpr hi)))).1
  have hx' := (abs_le.mp (hdiff hz (hm _ (right_mem_Icc.mpr hi)))).2
  have h₀ : g 0 = y := by simp [g]
  rw [h₀,sub_zero,abs_neg,abs_of_nonneg hr] at hx
  rw [h₀,sub_zero,abs_of_nonneg hr] at hx'
  have hb' := mul_le_mul_of_nonneg_left hb hr
  have hleft : f (-R) ≤ 0 := by
    unfold f
    linarith only [hx,hb',hr,show -(v y - q) ≤ R/2 by unfold R;linarith only [neg_le_abs (v y-q)]]
  have hright : 0 ≤ f R := by
    unfold f
    linarith only [hx',hb',hr,show v y - q ≤ R/2 by unfold R;linarith only [le_abs_self (v y-q)]]
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hi hf (show (0:ℝ) ∈ Icc (f (-R)) (f R)
    from ⟨hleft,hright⟩)
  have he : q + t*b = v (g t) := sub_eq_zero.mp ht'
  refine ⟨t,abs_le.mpr ht,hm _ ht,he,?_⟩
  intro s hs hs'
  have h := hdiff (hm _ ht) hs
  change q + s*b = v (g s) at hs'
  rw [← hs',← he,add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_pos (by linarith : 0 < b)] at h
  have hb₀ := mul_le_mul_of_nonneg_left hb (abs_nonneg (s-t))
  exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith only [h,abs_nonneg (s-t),hb₀]))

end RemovableSingularityLean.Weights
