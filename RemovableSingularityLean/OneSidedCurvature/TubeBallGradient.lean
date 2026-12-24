/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightTilt
public import RemovableSingularityLean.LocalGeometry.TangentVariation
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Variation of the projected height gradient

§4. Fix the sign of the second normal by comparison with
the first. A bound for the absolute cosine suffices to control the
difference of the two tangent projections.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3


open InnerProductSpace RemovalCriteria

private theorem tube_ball_project {n m v w : E3} {b : ℝ} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hv : ‖v‖ ≤ 2) (hb : ‖n - m‖ ≤ b) :
    ‖svProj n v‖ ≤ ‖svProj m w‖ + ‖v - w‖ + 4 * b := by
  have h₁ : ‖⟪m,v⟫ • (m - n)‖ ≤ 2 * b := by
    rw [norm_smul,Real.norm_eq_abs,norm_sub_rev m]
    exact mul_le_mul ((abs_real_inner_le_norm m v).trans (by rwa [hm,one_mul])) hb
      (norm_nonneg _) zero_le_two
  have h₂ : ‖⟪m - n,v⟫ • n‖ ≤ b * 2 := by
    rw [norm_smul,hn,mul_one,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ v).trans
      (mul_le_mul ((norm_sub_rev m n).le.trans hb) hv (norm_nonneg _) ((norm_nonneg _).trans hb))
  have h₃ : svProj n v - svProj m v = ⟪m,v⟫ • (m - n) + ⟪m - n,v⟫ • n := by
    change (v - ⟪n,v⟫ • n) - (v - ⟪m,v⟫ • m) = _
    rw [inner_sub_left,sub_smul,smul_sub]
    abel
  have h₄ : ‖svProj n v - svProj m v‖ ≤ 4 * b := by
    rw [h₃]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have h₅ : ‖svProj m v - svProj m w‖ ≤ ‖v - w‖ := by
    rw [← map_sub]
    exact tube_proj_le hm _
  linarith only [norm_le_norm_sub_add (svProj n v) (svProj m v),
    norm_le_norm_sub_add (svProj m v) (svProj m w),h₄,h₅]

theorem tube_ball_gradient {S : Set E3} {x y : E3} {h : E3 → ℝ} {b : ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hy : y ∈ S)
    (hdx : DifferentiableAt ℝ h x) (hdy : DifferentiableAt ℝ h y)
    (hv : ‖gradient h x‖ ≤ 2) (hb : 0 ≤ b)
    (hc : 2 * (1 - tangentCosine S (gapBaseNormal S x x) y) ≤ b ^ 2) :
    ‖gapBaseGradient S h x‖ ≤ ‖gapBaseGradient S h y‖ +
      ‖gradient h x - gradient h y‖ + 4 * b := by
  let n := gapBaseNormal S x x
  let m := gapBaseNormal S y y
  have hn : ‖n‖ = 1 := norm_gapBaseNormal hs hx
  have hm : ‖m‖ = 1 := norm_gapBaseNormal hs hy
  have he (z) (hz : z ∈ S) (hd : DifferentiableAt ℝ h z) :
      gapBaseGradient S h z = svProj (gapBaseNormal S z z) (gradient h z) := by
    obtain ⟨g,hg,hgn⟩ := exists_tangent_equation hs hz
    rw [higher_gradient_local hs hz hg hd,hgn]
    rfl
  rw [he x hx hdx,he y hy hdy]
  change 2 * (1 - |⟪m,n⟫|) ≤ b ^ 2 at hc
  by_cases ha : 0 ≤ ⟪m,n⟫
  · rw [abs_of_nonneg ha] at hc
    refine tube_ball_project hn hm hv ?_
    apply (sq_le_sq₀ (norm_nonneg _) hb).mp
    rw [norm_sub_sq_real,hn,hm,real_inner_comm m n]
    linarith only [hc]
  · have hm' := (norm_neg m).trans hm
    rw [abs_of_neg (lt_of_not_ge ha)] at hc
    have hu : ‖n - -m‖ ≤ b := by
      apply (sq_le_sq₀ (norm_nonneg _) hb).mp
      rw [norm_sub_sq_real,hn,hm',inner_neg_right,real_inner_comm m n]
      linarith only [hc]
    have hn' : svProj (-m) (gradient h y) = svProj m (gradient h y) := by
      change gradient h y - ⟪-m,gradient h y⟫ • -m = gradient h y - ⟪m,gradient h y⟫ • m
      rw [inner_neg_left,neg_smul,smul_neg,neg_neg]
    exact hn' ▸ tube_ball_project (w := gradient h y) hn hm' hv hu


end RemovableSingularityLean.OneSidedCurvature
