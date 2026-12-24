/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Products and the reciprocal of the transverse factor

§2. The product bounds are arranged to keep the separation as
an explicit factor. The transverse coefficient is at least one half.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set E} {γ L M : ℝ}

theorem nh_smul {f : E → ℝ} {g : E → F}
    (hf : nhBound U γ L f) (hg : nhBound U γ M g) :
    nhBound U γ (2*L*M) (fun x => f x • g x) := by
  constructor
  · intro x hx
    have hl := (norm_nonneg _).trans (hf.1 x hx)
    rw [norm_smul]
    exact mul_le_mul ((hf.1 x hx).trans (by linarith)) (hg.1 x hx) (norm_nonneg _) (by positivity)
  intro x hx y hy
  have hl := (norm_nonneg _).trans (hf.1 y hy)
  rw [show f x • g x - f y • g y = (f x - f y) • g x + f y • (g x - g y) by
    rw [sub_smul, smul_sub, sub_add_sub_cancel]]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul]
  exact (add_le_add (mul_le_mul (hf.2 x hx y hy) (hg.1 x hx) (norm_nonneg _) (by positivity))
    (mul_le_mul (hf.1 y hy) (hg.2 x hx y hy) (norm_nonneg _) hl)).trans (le_of_eq (by ring))

theorem nh_comp {f : E → Dual} {g : E → E →L[ℝ] E}
    (hf : nhBound U γ L f) (hg : nhBound U γ M g) :
    nhBound U γ (2*L*M) (fun x => (f x).comp (g x)) := by
  constructor
  · intro x hx
    have hl := (norm_nonneg _).trans (hf.1 x hx)
    exact ((f x).opNorm_comp_le (g x)).trans (mul_le_mul
      ((hf.1 x hx).trans (by linarith)) (hg.1 x hx) (norm_nonneg _) (by positivity))
  intro x hx y hy
  have hl := (norm_nonneg _).trans (hf.1 y hy)
  rw [show (f x).comp (g x) - (f y).comp (g y) =
      (f x - f y).comp (g x) + (f y).comp (g x - g y) by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, sub_add_sub_cancel]]
  refine (norm_add_le ..).trans ((add_le_add (ContinuousLinearMap.opNorm_comp_le ..)
    (ContinuousLinearMap.opNorm_comp_le ..)).trans ?_)
  exact (add_le_add (mul_le_mul (hf.2 x hx y hy) (hg.1 x hx) (norm_nonneg _) (by positivity))
    (mul_le_mul (hf.1 y hy) (hg.2 x hx y hy) (norm_nonneg _) hl)).trans (le_of_eq (by ring))

theorem nh_inv {f : E → ℝ} (hf : nhBound U γ L f) (hp : ∀ x ∈ U, 1/2 ≤ f x) :
    nhBound U γ (2+4*L) (fun x => (f x)⁻¹) := by
  have h (x) (hx : x ∈ U) : 0 < f x := by linarith [hp x hx]
  have hi (x) (hx : x ∈ U) : ‖(f x)⁻¹‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (h x hx)), inv_le_iff_one_le_mul₀ (h x hx)]
    linarith [hp x hx]
  constructor
  · intro x hx
    linarith [hi x hx, (norm_nonneg _).trans (hf.1 x hx)]
  intro x hx y hy
  rw [show (f x)⁻¹ - (f y)⁻¹ = (f x)⁻¹ * (f y)⁻¹ * (f y - f x) by
    have hx' := h x hx
    have hy' := h y hy
    field_simp, norm_mul, norm_mul, norm_sub_rev (f y)]
  refine (mul_le_mul (mul_le_mul (hi x hx) (hi y hy) (norm_nonneg _) (by norm_num))
    (hf.2 x hx y hy) (norm_nonneg _) (by norm_num)).trans ?_
  linarith only [show 0 ≤ dist x y ^ γ by positivity]

end RemovableSingularityLean.LocalGeometry
