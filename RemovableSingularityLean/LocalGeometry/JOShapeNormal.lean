/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOShape
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# The graph normal and its actual differential

Use scalar graph heights on n-perp extended constantly in the n
direction. A tangent vector on the graph pulls back to its horizontal
component. Differentiate the normalized normal and evaluate on those
pullbacks to recover the moving shape columns of §2.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff


open NormedSpace

local notation "D" => fderiv ℝ

private theorem normalize_derivative {w : E3 → E3} {x : E3}
    (hw : DifferentiableAt ℝ w x) (hne : w x ≠ 0) (v : E3) :
    let N := fun y => NormedSpace.normalize (w y)
    D N x v = ‖w x‖⁻¹ • (D w x v - ⟪N x,D w x v⟫ • N x) := by
  intro N
  have hr := hw.norm ℝ hne
  have hN : DifferentiableAt ℝ N x := (hr.inv (norm_ne_zero_iff.mpr hne)).smul hw
  have hunit : ∀ᶠ y in 𝓝 x, ‖N y‖ = 1 :=
    (hw.continuousAt.eventually_ne hne).mono fun _ hy => norm_normalize hy
  have hrr : (fun y => ⟪N y,N y⟫) =ᶠ[𝓝 x] Function.const E3 (1 : ℝ) := by
    filter_upwards [hunit] with y hy
    rw [real_inner_self_eq_norm_sq, hy, one_pow, Function.const_apply]
  have h := fderiv_inner_apply ℝ hN hN v
  rw [hrr.fderiv_eq, fderiv_const, real_inner_comm (N x)] at h
  change (0 : ℝ) = _ at h
  have horth : ⟪N x,D N x v⟫ = 0 := by linarith only [h]
  have he : (fun y => ‖w y‖ • N y) = w := funext fun _ => norm_smul_normalize _
  have hj := congrArg (fun L : E3 →L[ℝ] E3 => L v) (fderiv_fun_smul hr hN)
  simp only [he, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hj
  rw [hj, inner_add_right, real_inner_smul_right, real_inner_smul_right, horth,
    real_inner_self_eq_norm_sq, hunit.self_of_nhds, one_pow, mul_one, mul_zero,
    zero_add, add_sub_cancel_right, inv_smul_smul₀ (norm_ne_zero_iff.mpr hne)]

/-- Oriented graph normal. The scalar height is extended to be constant
along n. -/
@[expose] noncomputable def joGraphN (n : E3) (f : E3 → ℝ) (y : E3) :=
  NormedSpace.normalize (n - gradient f y)

variable {n g : E3} {f : E3 → ℝ} {e A B : Fin 2 → E3} {u t : ℝ}

/-- The chosen normal is unit and annihilates the lifted tangent plane. -/
theorem jo_graph_normal (hn : ‖n‖ = 1) {y : E3} (hp : ⟪n,gradient f y⟫ = 0) :
    ‖joGraphN n f y‖ = 1 ∧
    ∀ v, ⟪n,v⟫ = 0 → ⟪joGraphN n f y,v + D f y v • n⟫ = 0 := by
  have hlen := jo_normal_length hn hp
  have hne : n - gradient f y ≠ 0 := norm_pos_iff.mp (by rw [hlen]; positivity)
  refine ⟨norm_normalize hne, ?_⟩
  intro v hv
  rw [joGraphN, NormedSpace.normalize, real_inner_smul_left, inner_sub_left, inner_add_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, hv, real_inner_comm n
      (gradient f y), hp, real_inner_self_eq_norm_sq, hn, inner_gradient_left]
  simp

/-- Identify the explicit shape columns with dn applied to the
horizontal pullbacks of the moving frame. -/
theorem jo_graph_shape_columns (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (hg : ⟪n,g⟫ = 0)
    (hp : gradient f 0 = t • g)
    (hH : HasFDerivAt (gradient f) (-joMotionL e A B u t) 0) :
    joGraphN n f 0 = joMotionN n g t ∧
    ∀ i, let v := joMotionE n e g t i
         let w := v - ⟪n,v⟫ • n
         ⟪n,w⟫ = 0 ∧ w + D f 0 w • n = v ∧
           D (joGraphN n f) 0 w = joMotionS n e A g B u t i := by
  have hp0 : ⟪n,gradient f 0⟫ = 0 := by simp [hp, real_inner_smul_right, hg]
  have hlen := jo_normal_length hn hp0
  have hne : n - gradient f 0 ≠ 0 := norm_pos_iff.mp (by rw [hlen]; positivity)
  have heq : joGraphN n f 0 = joMotionN n g t := by
    rw [joGraphN, NormedSpace.normalize, hlen, hp]; rfl
  refine ⟨heq, ?_⟩
  intro i v w
  have hw : ⟪n,w⟫ = 0 := by simp [w, inner_sub_right, real_inner_smul_right, hn]
  have hv : ⟪n - gradient f 0,v⟫ = 0 := by
    have hh := (jo_motion_frame hn he ht hg t).2 i
    rw [← heq, joGraphN, NormedSpace.normalize, real_inner_smul_left] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hne))
  refine ⟨hw, ?_, ?_⟩
  · rw [← inner_gradient_left, show ⟪gradient f 0,w⟫ = ⟪n,v⟫ by
      rw [inner_sub_left] at hv
      unfold w
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm n (gradient f 0),
        hp0, mul_zero, sub_zero, (sub_eq_zero.mp hv).symm]]
    exact sub_add_cancel _ _
  · have hT : joColumn e A n = 0 := by simp [jo_column_apply, ht]
    have hL : joMotionL e A B u t n = 0 := by
      have hB : joColumn e B n = 0 := by simp [jo_column_apply, ht]
      simp [joMotionL, hT, hB]
    have hw' : joMotionL e A B u t w = joMotionL e A B u t v := by
      simp [w, hL]
    have hx := hH.const_sub n
    have hD : D (fun y => n - gradient f y) 0 w = joMotionL e A B u t v := by
      rw [hx.fderiv, neg_neg, hw']
    have hN := normalize_derivative hx.differentiableAt hne w
    change D (joGraphN n f) 0 w = ‖n - gradient f 0‖⁻¹ •
      (D (fun y => n - gradient f y) 0 w -
        ⟪joGraphN n f 0,D (fun y => n - gradient f y) 0 w⟫ • joGraphN n f 0) at hN
    rw [hD, heq, hlen, hp] at hN
    exact hN

end RemovableSingularityLean.LocalGeometry
