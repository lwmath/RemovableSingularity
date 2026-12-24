/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFrames
import RemovableSingularityLean.LocalGeometry.PolarDirection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Rotation of tangent frames

§5. Positive rotation moves the first vector
towards the second, preserving the tangent plane and orthonormality.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open LocalGeometry
open scoped Real RealInnerProductSpace

/-- Rotate the ordered frame through an angle in its own plane. -/
@[expose] noncomputable def fluxRotate (e : Fin 2 → E3) (t : ℝ) : Fin 2 → E3 :=
  ![Real.cos t • e 0 + Real.sin t • e 1, (-Real.sin t) • e 0 + Real.cos t • e 1]

theorem flux_rotate_ortho {e : Fin 2 → E3} {n : E3} (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (t : ℝ) :
    Orthonormal ℝ (fluxRotate e t) ∧ ∀ i, ⟪n,fluxRotate e t i⟫ = 0 := by
  constructor
  · obtain ⟨ha,hb,hab⟩ := ray_orthonormal (he.1 0) (he.1 1) (he.2 (by decide)) t
    change Orthonormal ℝ ![rayDirection (e 0) (e 1) t, rayTransverse (e 0) (e 1) t]
    simp [ha, hb, hab]
  intro i
  fin_cases i <;> simp [fluxRotate, inner_add_right, real_inner_smul_right, ht]

theorem flux_rotate_add (e : Fin 2 → E3) (t u : ℝ) :
    fluxRotate (fluxRotate e t) u = fluxRotate e (t+u) := by
  funext i
  fin_cases i <;> simp [fluxRotate, Real.cos_add, Real.sin_add] <;> module

theorem flux_rotate_zero (e : Fin 2 → E3) : fluxRotate e 0 = e := by
  funext i
  fin_cases i <;> simp [fluxRotate]

theorem flux_rotate_periodic (e : Fin 2 → E3) : Function.Periodic (fluxRotate e) (2*π) := by
  intro t
  simp only [fluxRotate, Real.cos_add_two_pi, Real.sin_add_two_pi]

end RemovableSingularityLean.IntrinsicFlux
