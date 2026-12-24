/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphShape
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hölder estimates for the normal height calculation

§2. Keep track of which factors scale with the
height. These estimates apply to the unnormalized fields as well.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

variable {F G : Type*} [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} {γ L M : ℝ}

/-- Simultaneous pointwise and Hölder bounds on an open graph disk. -/
@[expose] def nhBound (U : Set E) (γ L : ℝ) (f : E → F) : Prop :=
  (∀ x ∈ U, ‖f x‖ ≤ L) ∧ ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ L * dist x y ^ γ

theorem nh_mono {f : E → F} (h : nhBound U γ L f) (hl : L ≤ M) : nhBound U γ M f :=
  ⟨fun x hx => (h.1 x hx).trans hl,
    fun x hx y hy => (h.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hl (by positivity))⟩

theorem nh_add {f g : E → F} (hf : nhBound U γ L f) (hg : nhBound U γ M g) :
    nhBound U γ (L+M) (fun x => f x + g x) := by
  refine ⟨fun x hx => (norm_add_le ..).trans (add_le_add (hf.1 x hx) (hg.1 x hx)),?_⟩
  intro x hx y hy
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le ..).trans (add_le_add (hf.2 x hx y hy) (hg.2 x hx y hy))

theorem nh_sub {f g : E → F} (hf : nhBound U γ L f) (hg : nhBound U γ M g) :
    nhBound U γ (L+M) (fun x => f x - g x) := by
  refine ⟨fun x hx => (norm_sub_le ..).trans (add_le_add (hf.1 x hx) (hg.1 x hx)),?_⟩
  intro x hx y hy
  rw [sub_sub_sub_comm, add_mul]
  exact (norm_sub_le ..).trans (add_le_add (hf.2 x hx y hy) (hg.2 x hx y hy))

theorem nh_apply [NormedSpace ℝ F] {f : E → F →L[ℝ] G} {g : E → F}
    (hf : nhBound U γ L f) (hg : nhBound U γ M g) :
    nhBound U γ (2*L*M) (fun x => f x (g x)) := by
  constructor
  · intro x hx
    refine ((f x).le_of_opNorm_le (hf.1 x hx) _).trans ?_
    have hl := (norm_nonneg _).trans (hf.1 x hx)
    exact mul_le_mul (by linarith : L ≤ 2*L) (hg.1 x hx) (norm_nonneg _) (by positivity)
  intro x hx y hy
  have hl := (norm_nonneg _).trans (hf.1 x hx)
  rw [show f x (g x) - f y (g y) = (f x - f y) (g x) + f y (g x - g y) by
    rw [sub_apply, map_sub, sub_add_sub_cancel]]
  refine (norm_add_le ..).trans ?_
  have h₁ := ((f x - f y).le_of_opNorm_le (hf.2 x hx y hy) (g x)).trans
    (mul_le_mul_of_nonneg_left (hg.1 x hx) (by positivity))
  have h₂ := ((f y).le_of_opNorm_le (hf.1 y hy) (g x - g y)).trans
    (mul_le_mul_of_nonneg_left (hg.2 x hx y hy) hl)
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

end RemovableSingularityLean.LocalGeometry
