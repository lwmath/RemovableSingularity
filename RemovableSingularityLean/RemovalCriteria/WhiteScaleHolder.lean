/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.NormNum

/-!
# Hölder estimates after restoring the graph scale

§1 and §3. Multiplying the position and the height by a changes
the Hessian by a factor of a⁻¹. The disk of radius a r is the same for
all exponents. The additional distance factor depends on the exponent.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem scale_sub_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} (hb : 0 ≤ b) (A B : E) : ‖b • A - b • B‖ = b * ‖A - B‖ := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hb]

/-- The height and horizontal variables are dilated together, on one
fixed disk for the entire family of Hölder estimates. -/
theorem white_scale_holder {a r : ℝ} {f : Plane → ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc : ∀ y ∈ ball (0 : Plane) r, ContDiffAt ℝ 2 f y)
    (hh : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ ball (0 : Plane) r, ∀ z ∈ ball (0 : Plane) r,
        ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z‖ ≤ C * dist y z ^ γ) :
    let u := fun y : Plane => a * f (a⁻¹ • y)
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ ball (0 : Plane) (a * r), ∀ z ∈ ball (0 : Plane) (a * r),
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ C * dist y z ^ γ := by
  intro u
  have hai := (inv_pos.mpr ha).le
  have hball (y : Plane) (hy : y ∈ ball (0 : Plane) (a * r)) :
      a⁻¹ • y ∈ ball (0 : Plane) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hai, ← div_eq_inv_mul,
      ← div_lt_one hr, div_div, div_lt_one (mul_pos ha hr)]
    exact mem_ball_zero_iff.mp hy
  have hD : fderiv ℝ u = fun y => fderiv ℝ f (a⁻¹ • y) := by
    change fderiv ℝ (a • (fun y => f (a⁻¹ • y))) = _
    rw [fderiv_const_smul_field]
    funext y
    rw [Pi.smul_apply, fderiv_comp_smul, smul_inv_smul₀ ha.ne']
  have hH (y : Plane) (hy : y ∈ ball (0 : Plane) (a * r)) :
      HasFDerivAt (fderiv ℝ u) (a⁻¹ • fderiv ℝ (fderiv ℝ f) (a⁻¹ • y)) y := by
    rw [hD, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_comp_smul_smul_iff]
    have hd := (hc _ (hball y hy)).fderiv_right (m := 1) (by norm_num)
    exact (hd.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  intro γ hγ hγ'
  obtain ⟨C, hC, h⟩ := hh γ hγ hγ'
  refine ⟨a⁻¹ * C * (a⁻¹) ^ γ, mul_nonneg (mul_nonneg hai hC) (Real.rpow_nonneg hai _), ?_⟩
  intro y hy z hz
  rw [(hH y hy).fderiv, (hH z hz).fderiv]
  have hscale := scale_sub_norm hai
    (fderiv ℝ (fderiv ℝ f) (a⁻¹ • y)) (fderiv ℝ (fderiv ℝ f) (a⁻¹ • z))
  refine hscale.trans_le ?_
  apply (mul_le_mul_of_nonneg_left (h _ (hball y hy) _ (hball z hz)) hai).trans
  rw [dist_smul₀, Real.norm_of_nonneg hai, Real.mul_rpow hai dist_nonneg]
  simp only [mul_assoc, le_refl]

end RemovableSingularityLean.RemovalCriteria
