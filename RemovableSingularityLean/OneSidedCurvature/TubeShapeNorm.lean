/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightReference
public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Norm and image of the extended shape operator

§4. Project the derivative of
∇h = ‖∇h‖ N onto the tangent plane to bound the derivative of N.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry FiniteGenus RemovalCriteria Metric
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ

theorem tube_proj_le {n : E3} (hn : ‖n‖ = 1) (v : E3) : ‖svProj n v‖ ≤ ‖v‖ := by
  change ‖v - ⟪n,v⟫ • n‖ ≤ ‖v‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm n v]
  nlinarith [sq_nonneg ⟪v,n⟫]

theorem tube_unit_derivative {N : E3 → E3} {x : E3} (hd : DifferentiableAt ℝ N x)
    (hu : ∀ᶠ y in 𝓝 x, ‖N y‖ = 1) (v : E3) : ⟪N x,D N x v⟫ = 0 := by
  have hc : (fun y => ⟪N y,N y⟫) =ᶠ[𝓝 x] Function.const E3 (1 : ℝ) := by
    filter_upwards [hu] with y hy
    rw [real_inner_self_eq_norm_sq, hy, one_pow, Function.const_apply]
  have h := fderiv_inner_apply ℝ hd hd v
  rw [hc.fderiv_eq, fderiv_const, real_inner_comm (N x)] at h
  change (0 : ℝ) = _ at h
  linarith only [h]

theorem tube_shape_formula {h : E3 → ℝ} {x : E3} (hc : ContDiffAt ℝ 2 h x)
    (hp : gradient h x ≠ 0) :
    let N := leafNormal h
    let A := (D N x).comp (svProj (N x))
    DifferentiableAt ℝ N x ∧ (∀ v, ⟪N x,A v⟫ = 0) ∧
      ∀ z, ‖gradient h x‖ • D N x z = svProj (N x) (D (gradient h) x z) := by
  intro N A
  let g := gradient h
  have hg : DifferentiableAt ℝ g x := (jo_grad_contdiff hc).differentiableAt one_ne_zero
  have hu : ∀ᶠ y in 𝓝 x, ‖N y‖ = 1 := by
    filter_upwards [hg.continuousAt.eventually_ne hp] with y hy
    exact NormedSpace.norm_normalize hy
  have hn := hu.self_of_nhds
  have hd : DifferentiableAt ℝ N x := ((hg.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul hg
  have ht := tube_unit_derivative hd hu
  have he : (fun y => ‖g y‖ • N y) = g := funext fun y => NormedSpace.norm_smul_normalize _
  have hid (z : E3) : ‖g x‖ • D N x z = svProj (N x) (D g x z) := by
    have hh := ((hg.norm ℝ hp).hasFDerivAt.smul hd.hasFDerivAt).fderiv
    change D (fun y => ‖g y‖ • N y) x = _ at hh
    rw [he] at hh
    change _ = D g x z - ⟪N x,D g x z⟫ • N x
    rw [hh]
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply, inner_add_right,
      real_inner_smul_right,ht,real_inner_self_eq_norm_sq,hn,one_pow,mul_zero,
      mul_one,zero_add]
    abel
  exact ⟨hd,fun v => ht _,hid⟩

theorem tube_shape_norm {h : E3 → ℝ} {x : E3} (hc : ContDiffAt ℝ 2 h x)
    (hm : 1 ≤ ‖gradient h x‖) :
    let N := leafNormal h
    let A := (D N x).comp (svProj (N x))
    DifferentiableAt ℝ N x ∧ (∀ v, ⟪N x,A v⟫ = 0) ∧ ‖A‖ ≤ ‖D (gradient h) x‖ := by
  intro N A
  let g := gradient h
  obtain ⟨hd,ht,hid⟩ := tube_shape_formula hc (norm_pos_iff.mp (zero_lt_one.trans_le hm))
  have hn : ‖N x‖ = 1 := NormedSpace.norm_normalize
    (norm_pos_iff.mp (zero_lt_one.trans_le hm))
  refine ⟨hd,ht,ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_⟩
  intro v
  calc
    ‖A v‖ ≤ ‖g x‖ * ‖A v‖ := le_mul_of_one_le_left (norm_nonneg _) hm
    _ = ‖svProj (N x) (D (gradient h) x (svProj (N x) v))‖ := by
      rw [← hid,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
      rfl
    _ ≤ _ := (tube_proj_le hn _).trans (((D g x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (tube_proj_le hn _) (norm_nonneg _)))

end RemovableSingularityLean.OneSidedCurvature
