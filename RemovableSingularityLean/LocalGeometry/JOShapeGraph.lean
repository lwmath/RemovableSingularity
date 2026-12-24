/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOShapeChart
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module

/-!
# The Jacobi data of a C² tangent graph

§2. Recover the ambient shape columns from the derivative of
the unit normal, and the Hessian of the speed by projecting the derivative
of its tangential gradient. The graph center is horizontal at time zero.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff


local notation "D" => fderiv ℝ

/-- Apply the differential of the graph normal at the center to the
horizontal pullbacks of the indicated tangent frame. -/
@[expose] noncomputable def joGraphColumns (n : E3) (e : Fin 2 → E3) (f : E3 → ℝ)
    (i : Fin 2) : E3 :=
  D (joGraphN n f) 0 (e i - ⟪n,e i⟫ • n)

variable {n : E3} {e : Fin 2 → E3} {f U : E3 → ℝ}

/-- The moving frame is tangent and orthonormal, and the expressions
used in the linearization are exactly the normal and shape columns. -/
theorem jo_motion_data (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hf : ContDiffAt ℝ 2 f 0) (hU : ContDiffAt ℝ 2 U 0) (h0 : gradient f 0 = 0)
    (hft : ∀ᶠ y in 𝓝 (0 : E3), ⟪n,gradient f y⟫ = 0)
    (hUt : ∀ᶠ y in 𝓝 (0 : E3), ⟪n,gradient U y⟫ = 0) (t : ℝ) :
    let A := fun i => -(D (gradient f) 0 (e i))
    let B := fun i => D (gradient U) 0 (e i)
    let E := joMotionE n e (gradient U 0) t
    let N := joGraphN n (joHeight f U t) 0
    N = joMotionN n (gradient U 0) t ∧
    ‖N‖ = 1 ∧ Orthonormal ℝ E ∧ (∀ i, ⟪N,E i⟫ = 0) ∧
    (∀ i, let w := E i - ⟪n,E i⟫ • n
          ⟪n,w⟫ = 0 ∧ w + D (joHeight f U t) 0 w • n = E i) ∧
    joGraphColumns n E (joHeight f U t) = joMotionS n e A (gradient U 0) B (U 0) t := by
  intro A B E N
  obtain ⟨hp,hH⟩ := jo_height_jet hn he ht hf hU h0 hft hUt t
  have hg := hUt.self_of_nhds
  obtain ⟨hN,hS⟩ := jo_graph_shape_columns hn he ht hg hp hH
  obtain ⟨hE,hT⟩ := jo_motion_frame hn he ht hg t
  rw [show N = _ from hN]
  exact ⟨rfl, (jo_motion_unit hn hg t).1, hE, hT,
    fun i => ⟨(hS i).1, (hS i).2.1⟩, funext fun i => (hS i).2.2⟩

/-- At time zero the actual shape columns are the negative Hessian
columns of a horizontal graph. -/
theorem jo_graph_columns_zero (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (hf : ContDiffAt ℝ 2 f 0) (h0 : gradient f 0 = 0)
    (hft : ∀ᶠ y in 𝓝 (0 : E3), ⟪n,gradient f y⟫ = 0) :
    joGraphColumns n e f = (fun i => -(D (gradient f) 0 (e i))) := by
  let A := fun i => -(D (gradient f) 0 (e i))
  have ha (i) : ⟪n,A i⟫ = 0 := by
    rw [show A i = _ from rfl, inner_neg_right, (jo_horizontal_hessian hf hft).1, neg_zero]
  have hb (i) := (jo_horizontal_hessian hf hft).1 (e i)
  have heq := (jo_motion_data hn he ht hf hf h0 hft hft 0).2.2.2.2.2
  obtain ⟨_, hE, hS, _⟩ := jo_shape_motion hn he ht ha hft.self_of_nhds (f 0)
    (fun i => D (gradient f) 0 (e i)) hb
  rw [hE, hS] at heq
  simpa only [joHeight, zero_smul, add_zero] using heq

/-- At the center, projecting the ambient derivative of the tangential
gradient onto the tangent plane gives the horizontal Hessian of U. -/
theorem jo_speed_hessian (hn : ‖n‖ = 1) (hf : ContDiffAt ℝ 2 f 0)
    (hU : ContDiffAt ℝ 2 U 0) (h0 : gradient f 0 = 0)
    (hUt : ∀ᶠ y in 𝓝 (0 : E3), ⟪n,gradient U y⟫ = 0) (v : E3) :
    let N := joGraphN n f
    let W := fun y => gradient U y - ⟪N y,gradient U y⟫ • N y
    W 0 = gradient U 0 ∧
    D W 0 v - ⟪n,D W 0 v⟫ • n = D (gradient U) 0 v := by
  intro N W
  have hN0 : N 0 = n := by simp [N, joGraphN, NormedSpace.normalize, h0, hn]
  have hg := (jo_grad_contdiff hf).differentiableAt one_ne_zero
  have hw := (jo_grad_contdiff hU).differentiableAt one_ne_zero
  have hne : n - gradient f 0 ≠ 0 := by rw [h0, sub_zero]; exact norm_ne_zero_iff.mp (by simp [hn])
  have hd := hg.const_sub n
  have hN : DifferentiableAt ℝ N 0 :=
    ((hd.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hd
  refine ⟨by simp only [W, hN0, hUt.self_of_nhds, zero_smul, sub_zero], ?_⟩
  have hi := hN.inner ℝ hw
  have hh : D W 0 v = D (gradient U) 0 v -
      D (fun y => ⟪N y,gradient U y⟫) 0 v • n := by
    unfold W
    rw [fderiv_fun_sub hw (hi.fun_smul hN), fderiv_fun_smul hi hN]
    simp only [sub_apply, hN0, hUt.self_of_nhds, zero_smul, zero_add,
      ContinuousLinearMap.smulRight_apply]
  rw [hh, inner_sub_right, (jo_horizontal_hessian hU hUt).1, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  module

end RemovableSingularityLean.LocalGeometry
