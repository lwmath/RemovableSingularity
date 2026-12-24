/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHShiftBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-!
# Linear control of the gradient increment

§2. Along the displaced segment the derivative of the gradient
is the Hessian applied to the displacement. Its Hölder estimate has a
factor of the height, including when comparing two different segments.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)

local notation "D" => fderiv ℝ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem nh_segment_bound {f f' : ℝ → F} {L : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t‖ ≤ L) :
    ‖f 1 - f 0‖ ≤ L := by
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hb (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
  simpa only [sub_zero, norm_one, mul_one] using h

/-- Uniform Hölder control of the velocities gives the same estimate
for the difference of the endpoint fields. -/
theorem nh_segment_difference {U : Set E} {γ L : ℝ} {f a : ℝ → E → F}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, HasDerivAt (fun s => f s x) (a t x) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, nhBound U γ L (a t)) :
    nhBound U γ L (fun x => f 1 x - f 0 x) := by
  constructor
  · intro x hx
    exact nh_segment_bound (fun t ht => hd t ht x hx) (fun t ht => (hb t ht).1 x hx)
  intro x hx y hy
  rw [sub_sub_sub_comm]
  exact nh_segment_bound (fun t ht => (hd t ht x hx).sub (hd t ht y hy))
    (fun t ht => (hb t ht).2 x hx y hy)

/-- On every smaller disk, a displacement bounded in size and
Lipschitz constant by K b changes the gradient by O(b) in C^γ. -/
theorem nh_shift {H K r R γ : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hr : r ≤ R) (hR : R ≤ 1) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : E → ℝ) (g : E → E) (b : ℝ), 0 < b → b ≤ 1 →
      (∀ x ∈ ball (0 : E) R, ContDiffAt ℝ 2 v x) →
      nhBound (ball 0 R) γ H (D (D v)) →
      (∀ x ∈ ball (0 : E) r, x + g x ∈ ball 0 R) →
      (∀ x ∈ ball (0 : E) r, ‖g x‖ ≤ K * b) →
      (∀ x ∈ ball (0 : E) r, ∀ y ∈ ball 0 r, ‖g x - g y‖ ≤ K * b * dist x y) →
      nhBound (ball 0 r) γ (C * b) (fun x => D v (x + g x) - D v x) := by
  refine ⟨2 * (H * (1 + K)^γ) * (2 * K), by positivity, ?_⟩
  intro v g b _ hb hv h₂ hi hg hl
  have hG := nh_shift_lip_bound (hr.trans hR) hγ hγ' hg hl
  have hL (x) (hx : x ∈ ball (0 : E) r) (y) (hy : y ∈ ball (0 : E) r) :
      ‖g x - g y‖ ≤ K * dist x y := (hl x hx y hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le hb) dist_nonneg)
  let f := fun (t : ℝ) (x : E) => D v (x + t • g x)
  let a := fun (t : ℝ) (x : E) => D (D v) (x + t • g x) (g x)
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ ball (0 : E) r) :
      HasDerivAt (fun s => f s x) (a t x) t := by
    have hc := (hv _ (nh_shift_mem hr hi ht hx)).fderiv_right (m := 1) le_rfl
    have hs : HasDerivAt (fun s : ℝ => x + s • g x) (g x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (g x)).const_add x
    exact (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hs
  have ha (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      nhBound (ball 0 r) γ (2 * (H * (1 + K)^γ) * (2 * (K * b))) (a t) :=
    nh_apply (nh_shift_pullback hr hγ hK.le hH.le h₂ hi hL ht) hG
  rw [mul_assoc (2 * (H * (1 + K)^γ)), mul_assoc (2 : ℝ) K]
  simpa only [f, one_smul, zero_smul, add_zero] using nh_segment_difference hd ha

end RemovableSingularityLean.LocalGeometry
