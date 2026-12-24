/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Scalar equation for the normal intersection

§6. On the upper graph the height along the projected
normal line varies at most half as fast as the line parameter.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_normal_root {v : Plane → ℝ} {x p : Plane} {b : ℝ}
    (hx : x ∈ ball 0 (1 / 2)) (hp : ‖p‖ ≤ 1 / 4)
    (hv : ∀ z ∈ ball 0 1, ContDiffAt ℝ 2 v z)
    (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ v z‖ ≤ 2)
    (hg : v x - b ∈ Ioc (0 : ℝ) (1 / 4)) :
    ∃ t ∈ Ioc (0 : ℝ) (2 * (v x - b)), x - t • p ∈ ball 0 1 ∧ v (x - t • p) = b + t ∧
      ∀ s : ℝ, x - s • p ∈ ball 0 1 → v (x - s • p) = b + s → s = t := by
  let T := 2 * (v x - b)
  let F := fun t : ℝ => v (x - t • p) - b
  have hT : 0 ≤ T := mul_nonneg zero_le_two hg.1.le
  have hball (t : ℝ) (ht : t ∈ Icc 0 T) : x - t • p ∈ ball 0 1 := by
    rw [mem_ball,dist_zero_right] at hx ⊢
    refine lt_of_le_of_lt (norm_sub_le _ _) ?_
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    have ht' : t ≤ 1 / 2 := ht.2.trans (by unfold T; linarith only [hg.2])
    linarith only [hx,mul_le_mul_of_nonneg_left hp ht.1,ht']
  have hhalf {s t : ℝ} (hs : x - s • p ∈ ball 0 1) (ht : x - t • p ∈ ball 0 1) :
      |F s - F t| ≤ |s - t| / 2 := by
    have H := (convex_ball (0 : Plane) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hv z hz).differentiableAt (by decide)) hd ht hs
    rw [Real.norm_eq_abs,sub_sub_sub_cancel_left,← sub_smul,norm_smul,
      Real.norm_eq_abs,abs_sub_comm t s] at H
    unfold F
    rw [sub_sub_sub_cancel_right]
    linarith only [H,mul_le_mul_of_nonneg_left hp (abs_nonneg (s - t))]
  have hc : ContinuousOn F (Icc 0 T) := by
    have hvc : ContinuousOn v (ball 0 1) :=
      fun z hz => (hv z hz).continuousAt.continuousWithinAt
    exact (hvc.comp (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn
      hball).sub continuousOn_const
  have hzero : F 0 = v x - b := by simp [F]
  have hpos : 0 < F 0 := hzero.symm ▸ hg.1
  have hend : F T ≤ T := by
    have H := (abs_le.mp (hhalf (hball T (right_mem_Icc.mpr hT))
      (hball 0 (left_mem_Icc.mpr hT)))).2
    rw [sub_zero,abs_of_nonneg hT,hzero] at H
    unfold T at H ⊢
    linarith only [H]
  obtain ⟨t,ht,he⟩ := exists_mem_Icc_isFixedPt hc hT hpos.le hend
  change F t = t at he
  have ht' : 0 < t := ht.1.lt_of_ne fun h => hpos.ne' (h ▸ he)
  refine ⟨t,⟨ht',ht.2⟩,hball t ht,?_,?_⟩
  · exact sub_eq_iff_eq_add'.mp he
  intro s hs hs'
  have H := hhalf hs (hball t ht)
  rw [he,show F s = s from sub_eq_iff_eq_add'.mpr hs'] at H
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [H]))

end RemovableSingularityLean.OneSidedCurvature
