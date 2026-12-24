/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandRegular
public import RemovableSingularityLean.Weights.BandFoot
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Uniqueness on a normal line in the upper graph
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

open NormedSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

variable {S : Set E3} {c x e : E3} {j : Plane →ₗᵢ[ℝ] E3}
  {u v H : Plane → ℝ} {b : ℝ} {z : Plane}

theorem band_graph_unique (hb : 0 < b) (he : ‖e‖ = 1)
    (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) (hv : tubeWallUnit S c e b j v)
    (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ v z‖ ≤ 1/12)
    {w : Plane} (hw : ‖w‖ ≤ 1) {X Y : E3} {t : ℝ}
    (hx : X ∈ (fun y => c + b • (j y + v y • e)) '' ball 0 1)
    (hy : Y ∈ (fun y => c + b • (j y + v y • e)) '' ball 0 1)
    (ht : X - Y = t • (e - j w)) : X = Y := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  have hl := (convex_ball (0:Plane) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hv.1 z hz).differentiableAt (by decide)) hd hq hp
  rw [Real.norm_eq_abs] at hl
  have hperp (y : Plane) : ⟪e,j y⟫ = 0 := (hj _).mpr ⟨y,rfl⟩
  have hee : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  have hv' := congrArg (fun y => ⟪e,y⟫) ht
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,hperp,hee,mul_one,
    zero_add,sub_zero] at hv'
  have he' : b * (v p - v q) = t := by linarith only [hv']
  have hpq : b • (p-q) = -t • w := by
    apply j.injective
    rw [map_smul,map_sub,map_smul]
    have h' : b • (j p - j q) + t • e = t • (e-j w) := by
      rw [← ht]
      conv_lhs => rhs; rw [← he',mul_smul,sub_smul]
      module
    conv_rhs at h' => rw [smul_sub,sub_eq_add_neg,add_comm]
    exact (add_right_cancel h').trans (neg_smul _ _).symm
  have h₁ := congrArg norm hpq
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hb.le,norm_neg,Real.norm_eq_abs] at h₁
  have h₂ : |t| ≤ b * (1/12 * ‖p-q‖) := by
    rw [← he',abs_mul,abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left hl hb.le
  have hzero : b * ‖p-q‖ = 0 := by
    linarith only [h₁,h₂,mul_le_of_le_one_right (abs_nonneg t) hw,abs_nonneg t]
  have heq := sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hb.ne'))
  rw [heq]


end RemovableSingularityLean.Weights
