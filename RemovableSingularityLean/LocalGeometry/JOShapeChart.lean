/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOShapeNormal
public import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The graph variation in a tangent chart

§2. Extend f and the scalar speed U constantly in the
original normal direction. The graph path uses a vertical velocity
whose normal component is U at every point, and whose tangential
component vanishes at the center. All the differentiations of the
moving shape below take place at that center.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff


local notation "D" => fderiv ℝ

/-- Perturbed height for the graph variation. -/
@[expose] noncomputable def joHeight (f U : E3 → ℝ) (t : ℝ) : E3 → ℝ :=
  f + t • joVerticalSpeed f U

variable {n : E3} {e : Fin 2 → E3} {f U : E3 → ℝ} {x : E3}

/-- Horizontal extensions have Hessians with two horizontal slots. -/
theorem jo_horizontal_hessian (hf : ContDiffAt ℝ 2 f x)
    (ht : ∀ᶠ y in 𝓝 x, ⟪n,gradient f y⟫ = 0) :
    (∀ v, ⟪n,D (gradient f) x v⟫ = 0) ∧ D (gradient f) x n = 0 := by
  have hh (v) : ⟪n,D (gradient f) x v⟫ = 0 := by
    have hc : (fun y => ⟪n,gradient f y⟫) =ᶠ[𝓝 x] Function.const E3 (0 : ℝ) := ht
    have h := fderiv_inner_apply ℝ (differentiableAt_const n)
      ((jo_grad_contdiff hf).differentiableAt one_ne_zero) v
    rw [hc.fderiv_eq, fderiv_const, fderiv_fun_const] at h
    simpa using h.symm
  refine ⟨hh, ext_inner_right ℝ fun v => ?_⟩
  rw [jo_grad_inner hf, hf.isSymmSndFDerivAt (by norm_num) _ _, ← jo_grad_inner hf,
    real_inner_comm n, hh, inner_zero_left]

/-- Recover the horizontal Hessian operator from its two columns. -/
theorem jo_columns_hessian (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hf : ContDiffAt ℝ 2 f x) (hft : ∀ᶠ y in 𝓝 x, ⟪n,gradient f y⟫ = 0) :
    joColumn e (fun i => D (gradient f) x (e i)) = D (gradient f) x := by
  ext1 v
  have hv : ⟪n,v - ⟪n,v⟫ • n⟫ = 0 := by
    simp [inner_sub_right, real_inner_smul_right, hn]
  have h := congrArg (D (gradient f) x) (jo_tangent_expansion hn he ht hv)
  simpa only [jo_column_apply, map_sum, map_smul, map_sub, inner_sub_left,
    real_inner_smul_left, ht, mul_zero, sub_zero, (jo_horizontal_hessian hf hft).2,
    smul_zero] using h

/-- At every point the vertical velocity has prescribed normal part.
At a horizontal center its tangential component is zero. -/
theorem jo_motion_speed (hn : ‖n‖ = 1) (hft : ⟪n,gradient f x⟫ = 0) (U : E3 → ℝ)
    (a : E3) :
    let V := joVerticalSpeed f U x • n
    HasDerivAt (fun t => a + (x + joHeight f U t x • n)) V 0 ∧
    ⟪joGraphN n f x,V⟫ = U x ∧ (gradient f x = 0 → V = U x • n) := by
  intro V
  have hlen := jo_normal_length hn hft
  refine ⟨?_, ?_, ?_⟩
  · have hh := ((((hasDerivAt_id' (0 : ℝ)).smul_const (joVerticalSpeed f U x)).const_add
        (f x)).smul_const n).const_add x
    simpa [V, joHeight] using! hh.const_add a
  · unfold V
    rw [joGraphN, NormedSpace.normalize, hlen, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, real_inner_self_eq_norm_sq, hn, real_inner_comm n (gradient f x),
      hft, sub_zero, one_pow, mul_one, joVerticalSpeed]
    field_simp
  · intro hx
    simp [V, joVerticalSpeed, hx]

private theorem speed_diff (hf : ContDiffAt ℝ 2 f x) (hU : ContDiffAt ℝ 2 U x) :
    DifferentiableAt ℝ (joVerticalSpeed f U) x := by
  have hg := (jo_grad_contdiff hf).differentiableAt one_ne_zero
  exact (hU.differentiableAt (by decide)).mul
    (((hg.norm_sq ℝ).const_add 1).sqrt (by positivity))

theorem jo_height_grad (hf : ContDiffAt ℝ 2 f x) (hU : ContDiffAt ℝ 2 U x) (t : ℝ) :
    gradient (joHeight f U t) x = gradient f x + t • gradient (joVerticalSpeed f U) x := by
  apply (toDual ℝ E3).injective
  simp only [map_add, map_smul, toDual_gradient, joHeight,
    fderiv_add (hf.differentiableAt (by decide)) ((speed_diff hf hU).const_smul t),
    fderiv_const_smul_field, Pi.smul_apply]

/-- The extension remains horizontal throughout the vertical variation. -/
theorem jo_height_horizontal (hf : ContDiffAt ℝ 2 f x) (hU : ContDiffAt ℝ 2 U x)
    (hft : ∀ᶠ y in 𝓝 x, ⟪n,gradient f y⟫ = 0) (hUt : ⟪n,gradient U x⟫ = 0) (t : ℝ) :
    ⟪n,gradient (joHeight f U t) x⟫ = 0 := by
  rw [jo_height_grad hf hU, jo_vertical_gradient hf hU]
  simp only [inner_add_right, real_inner_smul_right, hUt, hft.self_of_nhds,
    (jo_horizontal_hessian hf hft).1, mul_zero, add_zero]

/-- The height gradient and Hessian along the entire time line at
the chosen center, for horizontal C² data. -/
theorem jo_height_jet (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hf : ContDiffAt ℝ 2 f 0) (hU : ContDiffAt ℝ 2 U 0) (h0 : gradient f 0 = 0)
    (hft : ∀ᶠ y in 𝓝 (0 : E3), ⟪n,gradient f y⟫ = 0)
    (hUt : ∀ᶠ y in 𝓝 (0 : E3), ⟪n,gradient U y⟫ = 0) (t : ℝ) :
    let A := fun i => -(D (gradient f) 0 (e i))
    let B := fun i => D (gradient U) 0 (e i)
    gradient (joHeight f U t) 0 = t • gradient U 0 ∧
    HasFDerivAt (gradient (joHeight f U t)) (-joMotionL e A B (U 0) t) 0 := by
  intro A B
  obtain ⟨hp,hq⟩ := jo_vertical_jet hf hU h0
  refine ⟨by rw [jo_height_grad hf hU, h0, hp, zero_add], ?_⟩
  have hA : joColumn e A = -D (gradient f) 0 := by
    rw [← jo_columns_hessian hn he ht hf hft]
    ext1 v
    simp only [jo_column_apply, A, smul_neg, Finset.sum_neg_distrib, neg_apply]
  have hB : joColumn e B = D (gradient U) 0 := jo_columns_hessian hn he ht hU hUt
  have hg : gradient (joHeight f U t) =ᶠ[𝓝 0]
      gradient f + t • gradient (joVerticalSpeed f U) := by
    filter_upwards [hf.eventually (by simp), hU.eventually (by simp)] with y hy hy'
    exact jo_height_grad hy hy' t
  apply HasFDerivAt.congr_of_eventuallyEq _ hg
  have h := ((jo_grad_contdiff hf).differentiableAt one_ne_zero).hasFDerivAt.add (hq.const_smul t)
  simpa [joMotionL, hA, hB, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using! h

end RemovableSingularityLean.LocalGeometry
