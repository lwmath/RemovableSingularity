/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOShapeFrame
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical speed for a prescribed normal variation

§2. The graph speed V = U √(1 + |Df|²) has normal
component U. Although f is only C², its vanishing slope at the
center ensures that the gradient of V is differentiable there.
The term from differentiating the area factor is U A².
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff


open Asymptotics
local notation "D" => fderiv ℝ

/-- The factor beside a vanishing vector need only be continuous. -/
private theorem derivative_apply_zero {p : E3 → E3} {L : E3 → E3 →L[ℝ] E3}
    (hL : ContinuousAt L 0) (hp : DifferentiableAt ℝ p 0) (h0 : p 0 = 0) :
    HasFDerivAt (fun y => L y (p y)) ((L 0).comp (D p 0)) 0 := by
  obtain ⟨C,hC,hb⟩ := hp.hasFDerivAt.isBigO_sub.exists_pos
  have ho : (fun y => L y (p y) - L 0 (p y)) =o[𝓝 0] fun y => y - (0 : E3) := by
    refine IsLittleO.of_bound fun c hc => ?_
    have hs : ∀ᶠ y in 𝓝 (0 : E3), ‖L y - L 0‖ < c / C :=
      (hL.sub continuousAt_const).norm.eventually (gt_mem_nhds (by
        simpa using div_pos hc hC))
    filter_upwards [hs, hb.bound] with y hy hy'
    rw [h0, sub_zero] at hy'
    calc
      _ ≤ ‖L y - L 0‖ * ‖p y‖ := (L y - L 0).le_opNorm _
      _ ≤ (c / C) * (C * ‖y - 0‖) := mul_le_mul hy.le hy' (norm_nonneg _) (by positivity)
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  have hh := (L 0).hasFDerivAt.comp (0 : E3) hp.hasFDerivAt
  apply HasFDerivAt.of_isLittleO
  simpa only [Function.comp_apply, h0, map_zero, sub_zero, ← add_sub_assoc,
    sub_add_cancel] using! ho.add hh.isLittleO

/-- Vertical graph speed corresponding to the normal speed U. -/
@[expose] noncomputable def joVerticalSpeed (f U : E3 → ℝ) (y : E3) : ℝ :=
  U y * √(1 + ‖gradient f y‖ ^ 2)

variable {f U : E3 → ℝ} {x : E3}

theorem jo_grad_contdiff (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (gradient f) x :=
  (toDual ℝ E3).symm.contDiff.contDiffAt.comp x (hf.fderiv_right (m := 1) (by decide))

theorem jo_grad_inner (hf : ContDiffAt ℝ 2 f x) (v w : E3) :
    ⟪D (gradient f) x v,w⟫ = D (D f) x v w := by
  have hd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h := (toDual ℝ E3).symm.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt
  change HasFDerivAt (gradient f) _ x at h
  rw [h.fderiv]
  exact toDual_symm_apply

private theorem scale_derivative (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fun y => √(1 + ‖gradient f y‖ ^ 2))
      ((1 / (2 * √(1 + ‖gradient f x‖ ^ 2))) •
        (2 • (innerSL ℝ (gradient f x)).comp (D (gradient f) x))) x :=
  ((((jo_grad_contdiff hf).differentiableAt one_ne_zero).hasFDerivAt.norm_sq.const_add 1).sqrt
    (by positivity))

theorem jo_vertical_gradient (hf : ContDiffAt ℝ 2 f x) (hU : ContDiffAt ℝ 2 U x) :
    gradient (joVerticalSpeed f U) x =
      √(1 + ‖gradient f x‖ ^ 2) • gradient U x +
        (U x / √(1 + ‖gradient f x‖ ^ 2)) • (D (gradient f) x (gradient f x)) := by
  have hh := (hU.differentiableAt (by decide)).hasFDerivAt.mul (scale_derivative hf)
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, show D (joVerticalSpeed f U) x = _ from hh.fderiv,
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, jo_grad_inner hf, hf.isSymmSndFDerivAt (by norm_num) _ _,
    ← jo_grad_inner hf, real_inner_comm (gradient f x)]
  simp only [add_apply, smul_apply, smul_eq_mul, two_smul, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  ring

/-- Second jet of the speed at a horizontal tangent. No derivative of
the Hessian of f occurs. -/
theorem jo_vertical_jet (hf : ContDiffAt ℝ 2 f 0) (hU : ContDiffAt ℝ 2 U 0)
    (h0 : gradient f 0 = 0) :
    gradient (joVerticalSpeed f U) 0 = gradient U 0 ∧
    HasFDerivAt (gradient (joVerticalSpeed f U))
      (D (gradient U) 0 + U 0 • (D (gradient f) 0).comp (D (gradient f) 0)) 0 := by
  constructor
  · rw [jo_vertical_gradient hf hU, h0]; simp
  have hs : HasFDerivAt (fun y => √(1 + ‖gradient f y‖ ^ 2)) (0 : E3 →L[ℝ] ℝ) 0 := by
    simpa [h0] using! scale_derivative hf
  have hp := jo_grad_contdiff hf
  have hd := hp.differentiableAt one_ne_zero
  have hH := derivative_apply_zero (hp.continuousAt_fderiv one_ne_zero) hd h0
  have hV : DifferentiableAt ℝ (fun y => U y / √(1 + ‖gradient f y‖ ^ 2)) 0 := by
    simp only [div_eq_mul_inv]
    exact (hU.differentiableAt (by decide)).mul (hs.differentiableAt.inv (by positivity))
  have h1 := hs.smul ((jo_grad_contdiff hU).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := hV.hasFDerivAt.smul hH
  let G := fun y => √(1 + ‖gradient f y‖ ^ 2) • gradient U y +
    (U y / √(1 + ‖gradient f y‖ ^ 2)) • (D (gradient f) y (gradient f y))
  have hg : gradient (joVerticalSpeed f U) =ᶠ[𝓝 0] G := by
    filter_upwards [hf.eventually (by simp), hU.eventually (by simp)] with y hy hy'
    exact jo_vertical_gradient hy hy'
  apply HasFDerivAt.congr_of_eventuallyEq _ hg
  simpa [h0, G] using! h1.add h2

end RemovableSingularityLean.LocalGeometry
