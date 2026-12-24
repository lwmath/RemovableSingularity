/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeak
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Dilation of a planar equation

Use the slope-preserving normalization. Both the Hessian and the
right hand side acquire a factor of the spatial scale. On each
convex disk with controlled Hessian, the two-point coefficient
bounds become Lipschitz bounds in the independent variable.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ


/-- Dilation identities, including the operator norm of the second derivative. -/
theorem slope_scale (u : Plane → ℝ) (a : Plane) {t : ℝ} (ht : 0 < t) :
    let α := fun z => a + t • z
    let w := fun z => t⁻¹ * u (α z)
    (∀ z, fderiv ℝ w z = fderiv ℝ u (α z)) ∧
    (∀ z, fderiv ℝ (fderiv ℝ w) z = t • fderiv ℝ (fderiv ℝ u) (α z)) ∧
    (∀ z, ‖fderiv ℝ (fderiv ℝ w) z‖ = t * ‖fderiv ℝ (fderiv ℝ u) (α z)‖) := by
  intro α w
  have hw : fderiv ℝ w = fun z => fderiv ℝ u (α z) := by
    change fderiv ℝ (t⁻¹ • (fun z => u (a + t • z))) = _
    rw [fderiv_const_smul_field]
    ext1 z
    rw [Pi.smul_apply, fderiv_comp_smul (f := fun z => u (a + z)),
      fderiv_comp_add_left, inv_smul_smul₀ ht.ne']
  have hh (z : Plane) : fderiv ℝ (fderiv ℝ w) z = t • fderiv ℝ (fderiv ℝ u) (α z) := by
    rw [hw]
    unfold α
    rw [fderiv_comp_smul (f := fun z => fderiv ℝ u (a + z)), fderiv_comp_add_left]
  refine ⟨congrFun hw, hh, fun z => ?_⟩
  rw [hh]
  exact norm_smul_of_nonneg ht.le (fderiv ℝ (fderiv ℝ u) (α z))

/-- Lipschitz control in the base variable of any coefficient satisfying
the indicated bound along the jet of the solution. -/
theorem slope_lipschitz {u : Plane → ℝ} {K H s : ℝ} (hK : 0 < K)
    (hc : ∀ x ∈ ball (0 : Plane) s, ContDiffAt ℝ 2 u x)
    (hh : ∀ x ∈ ball (0 : Plane) s, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H)
    {x y : Plane} (hx : x ∈ ball (0 : Plane) s) (hy : y ∈ ball (0 : Plane) s)
    {a : ℝ} (ha : a ≤ K * (dist x y + ‖fderiv ℝ u x - fderiv ℝ u y‖)) :
    a ≤ K * (1 + H) * dist x y := by
  have h := (convex_ball (0 : Plane) s).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((hc z hz).fderiv_right (m := 1) (by decide)).differentiableAt
      one_ne_zero) hh hy hx
  rw [← dist_eq_norm x y] at h
  rw [mul_assoc, add_mul, one_mul]
  exact ha.trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) hK.le)

end RemovableSingularityLean.LocalGeometry
