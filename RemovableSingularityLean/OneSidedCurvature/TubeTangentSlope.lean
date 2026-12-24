/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Slope of a tangent graph after rescaling

§6. Orthogonal projection identifies each point of the
unit graph with its original parameter. The common rescaling of the
base and height leaves the first derivative unchanged there.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

theorem tube_tangent_slope {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v : Plane → ℝ} {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (he : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) (hd0 : D u 0 = 0)
    (hw : ∀ z ∈ ball 0 (1 / 2048), ContDiffAt ℝ 2 u z)
    (h₂ : ∀ z ∈ ball 0 (1 / 2048), ‖D (D u) z‖ ≤ 54) :
    let S₀ := (fun z => i z + u z • e) '' ball 0 (1 / 2048)
    tubeWallUnit S₀ 0 e d i v →
      (∀ z ∈ ball 0 1, ‖gradient v z‖ ≤ 1 / 4) ∧
      ∀ z ∈ ball 0 1, ∀ w ∈ ball 0 1, ‖gradient v z - gradient v w‖ ≤ 54 * ‖z - w‖ := by
  intro S₀ hv
  let P := i.toContinuousLinearMap.adjoint
  have hPi (z) : P (i z) = z := DFunLike.congr_fun i.adjoint_comp_self z
  have hPe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,map_zero,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self]
  have hgraph (y) (hy : y ∈ ball (0 : Plane) 1) :
      d • y ∈ ball (0 : Plane) (1 / 2048) ∧ v y = d⁻¹ * u (d • y) := by
    have H : d • (i y + v y • e) ∈ S₀ := by simpa only [zero_add] using (hv.2.2 y hy).1
    obtain ⟨z,hz,hzy⟩ := H
    have hz' := congrArg P hzy
    simp only [map_add,map_smul,hPe,smul_zero,add_zero,hPi] at hz'
    have hh := congrArg (fun x => ⟪e,x⟫) hzy
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,
      one_pow,mul_one,(hi _).mpr ⟨z,rfl⟩,(hi _).mpr ⟨y,rfl⟩,zero_add] at hh
    rw [hz'] at hz hh
    exact ⟨hz,by rw [hh,inv_mul_cancel_left₀ hd.1.ne']⟩
  have hD (z) (hz : z ∈ ball (0 : Plane) 1) : D v z = D u (d • z) := by
    have h : v =ᶠ[𝓝 z] d⁻¹ • (fun y => u (d • y)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (hgraph y hy).2
    rw [h.fderiv_eq,fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,
      inv_smul_smul₀ hd.1.ne']
  have hl {x y : Plane} (hx : x ∈ ball 0 (1 / 2048)) (hy : y ∈ ball 0 (1 / 2048)) :=
    (convex_ball (0 : Plane) (1 / 2048)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hw z hz).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero) h₂ hx hy
  constructor
  · intro z hz
    have hm := (hgraph z hz).1
    have h := hl (mem_ball_self (by norm_num)) hm
    rw [hd0,sub_zero,sub_zero] at h
    rw [gradient,(toDual ℝ Plane).symm.norm_map,hD z hz]
    linarith only [h,mem_ball_zero_iff.mp hm]
  intro z hz w hw'
  rw [gradient,gradient,← map_sub,(toDual ℝ Plane).symm.norm_map,hD z hz,hD w hw']
  refine (hl (hgraph w hw').1 (hgraph z hz).1).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hd.1.le]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hd.2) (by norm_num)

end RemovableSingularityLean.OneSidedCurvature
