/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLFrameMean
import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chord bound for the rotation between two oriented frames

The principal argument of the second direction in the first frame
selects a rotation of length at most π. Jordan's inequality then
controls this length by the Euclidean chord.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open LocalGeometry
open scoped Real RealInnerProductSpace

theorem flux_orbit_chord {n b c : E3} (hn : ‖n‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪n,b⟫ = 0)
    (hc : ‖c‖ = 1) (ht : ⟪n,c⟫ = 0) :
    ∃ t : ℝ, fluxRotate (fluxOrientedFrame n b) t = fluxOrientedFrame n c ∧
      |t| ≤ π/2 * ‖b-c‖ := by
  let e := fluxOrientedFrame n b
  obtain ⟨he,hperp⟩ := flux_oriented_frame hn hb ho
  have hex := jo_tangent_expansion hn he hperp ht
  rw [Fin.sum_univ_two] at hex
  let z : ℂ := ⟨⟪c,e 0⟫,⟪c,e 1⟫⟩
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm]
    have h := congrArg (fun w => ⟪c,w⟫) hex
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hc] at h
    exact h
  have hcos : Real.cos z.arg = ⟪c,b⟫ := by
    rw [Complex.cos_arg (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)),hz,div_one]
    rfl
  refine ⟨z.arg,?_,?_⟩
  · have hrot : fluxRotate e z.arg 0 = c := by
      change Real.cos z.arg • e 0 + Real.sin z.arg • e 1 = c
      rw [hcos,Complex.sin_arg,hz,div_one]
      exact hex
    exact (flux_rotate_oriented hn ho z.arg).trans (congrArg (fluxOrientedFrame n) hrot)
  · have h := Real.cos_le_one_sub_mul_cos_sq z.abs_arg_le_pi
    rw [hcos,div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ (sq_pos_of_pos Real.pi_pos)] at h
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,norm_sub_sq_real,hb,hc,real_inner_comm c b]
    linarith only [h]

end RemovableSingularityLean.IntrinsicFlux
