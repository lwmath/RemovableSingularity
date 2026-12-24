/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A moving frame for the Jacobi calculation

§2. In a tangent graph the perturbed slope at the center
is t g. Rotate the original frame to the new normal plane by reflecting
the tangent vectors across the bisecting plane. The frame has zero
tangential rotation at time zero.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff


/-- Reciprocal graph area factor. -/
@[expose] noncomputable def joSlopeScale (p : E3) : ℝ := (√(1 + ‖p‖ ^ 2))⁻¹

/-- The oriented normal of the graph with central slope t g. -/
@[expose] noncomputable def joMotionN (n g : E3) (t : ℝ) : E3 :=
  joSlopeScale (t • g) • (n - t • g)

/-- An orthonormal frame on the moving tangent plane. -/
@[expose] noncomputable def joMotionE (n : E3) (e : Fin 2 → E3) (g : E3) (t : ℝ)
    (i : Fin 2) : E3 :=
  let v := joMotionN n g t
  e i - (⟪v, e i⟫ / (1 + ⟪v,n⟫)) • (v + n)

variable {n g : E3} {e : Fin 2 → E3}

/-- Length of the unnormalized normal. -/
theorem jo_normal_length (hn : ‖n‖ = 1) {p : E3} (hp : ⟪n,p⟫ = 0) :
    ‖n - p‖ = √(1 + ‖p‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (n - p)), norm_sub_sq_real, hn, hp]
  simp

theorem jo_motion_unit (hn : ‖n‖ = 1) (hg : ⟪n,g⟫ = 0) (t : ℝ) :
    ‖joMotionN n g t‖ = 1 ∧ 0 < ⟪joMotionN n g t,n⟫ := by
  have hp : ⟪n,t • g⟫ = 0 := by simp [real_inner_smul_right, hg]
  have h : 0 < joSlopeScale (t • g) := by unfold joSlopeScale; positivity
  constructor
  · rw [joMotionN, norm_smul_of_nonneg h.le, jo_normal_length hn hp, joSlopeScale]
    exact inv_mul_cancel₀ (by positivity)
  · rw [joMotionN, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      hn, real_inner_comm n (t • g), hp, sub_zero, one_pow, mul_one]
    exact h

/-- The graph frame remains orthonormal and tangent at every time. -/
theorem jo_motion_frame (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hg : ⟪n,g⟫ = 0) (t : ℝ) :
    Orthonormal ℝ (joMotionE n e g t) ∧ ∀ i, ⟪joMotionN n g t,joMotionE n e g t i⟫ = 0 := by
  obtain ⟨hv, hvn⟩ := jo_motion_unit hn hg t
  let v := joMotionN n g t
  have hd : 0 < 1 + ⟪v,n⟫ := by unfold v; positivity
  have hlen : ⟪v+n,v+n⟫ = 2 * (1 + ⟪v,n⟫) := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm n v,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, show ‖v‖ = 1 from hv]
    ring
  have hs (i) : ⟪v+n,e i⟫ = ⟪v,e i⟫ := by rw [inner_add_left, ht, add_zero]
  let w := fun i => ⟪v,e i⟫ / (1 + ⟪v,n⟫)
  constructor
  · refine orthonormal_iff_ite.mpr fun i j => ?_
    change ⟪e i - w i • (v+n),e j - w j • (v+n)⟫ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (v+n) (e i), hs, hs, hlen, ← orthonormal_iff_ite.mp he]
    unfold w
    field_simp
    ring
  · intro i
    change ⟪v, e i - w i • (v+n)⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      show ‖v‖ = 1 from hv, one_pow, show w i = _ from rfl, div_mul_cancel₀ _ hd.ne', sub_self]

theorem jo_motion_zero (ht : ∀ i, ⟪n,e i⟫ = 0) (g : E3) :
    joMotionN n g 0 = n ∧ joMotionE n e g 0 = e := by
  have hv : joMotionN n g 0 = n := by simp [joMotionN, joSlopeScale]
  exact ⟨hv, funext fun i => by simp [joMotionE, hv, ht]⟩

theorem jo_scale_deriv (g : E3) :
    HasDerivAt (fun t : ℝ => joSlopeScale (t • g)) 0 0 := by
  have hh := ((hasDerivAt_id' (0 : ℝ)).smul_const g).norm_sq
  have hu := ((hh.const_add 1).sqrt (by positivity)).inv (by positivity)
  simpa [joSlopeScale] using! hu

theorem jo_normal_deriv (n g : E3) :
    HasDerivAt (joMotionN n g) (-g) 0 := by
  have hh := ((hasDerivAt_id' (0 : ℝ)).smul_const g).const_sub n
  simpa [joMotionN, joSlopeScale] using! (jo_scale_deriv g).smul hh

/-- The first variation of each frame vector is purely normal. -/
theorem jo_frame_deriv (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n,e i⟫ = 0) (g : E3) (i : Fin 2) :
    HasDerivAt (fun t => joMotionE n e g t i) (⟪g,e i⟫ • n) 0 := by
  have hv := jo_normal_deriv n g
  have hi := hv.inner ℝ (hasDerivAt_const (0 : ℝ) (e i))
  have hd := (hv.inner ℝ (hasDerivAt_const (0 : ℝ) n)).const_add 1
  have h0 := (jo_motion_zero ht g).1
  have hd0 : 1 + ⟪joMotionN n g 0,n⟫ ≠ 0 := by simp [h0, hn]
  have h := ((hi.div hd hd0).smul (hv.add_const n)).const_sub (e i)
  convert! h using 1
  rw [h0]
  simp [ht, hn, ← two_smul ℝ n, smul_smul]
  ring_nf
  simp [h0, ht]

end RemovableSingularityLean.LocalGeometry
