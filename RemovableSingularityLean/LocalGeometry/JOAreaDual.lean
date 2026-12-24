/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOAreaBase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Reciprocal tangent vectors of a regular patch

§2. The two-dimensional cofactor formula gives
the reciprocal frame at the same regularity as the tangent fields.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- Reciprocal frame in the two coordinate directions of X. -/
@[expose] noncomputable def joDual (X : Plane → Space) (i : Fin 2) (x : Plane) : Space :=
  let v := D X x (e i)
  let w := D X x (e (1 - i))
  (joArea X x * joArea X x)⁻¹ • (⟪w, w⟫ • v - ⟪v, w⟫ • w)

/-- Smoothness, tangency and reciprocity of the coordinate duals. -/
theorem jo_dual {X : Plane → Space} {n : Space} {x : Plane}
    (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (ht : ∀ i, ⟪n, D X x (e i)⟫ = 0) :
    (∀ i, ContDiffAt ℝ 1 (joDual X i) x) ∧ (∀ i, ⟪n, joDual X i x⟫ = 0) ∧
      ∀ i j, ⟪joDual X i x, D X x (e j)⟫ = if i = j then 1 else 0 := by
  let T := fun i => D X x (e i)
  have hA := jo_area_smooth hc hi
  have hp := mul_ne_zero (gapJac_pos hi).ne' (gapJac_pos hi).ne'
  have hc' (i) : ContDiffAt ℝ 1 (fun y => D X y (e i)) x :=
    (hc.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hv := hc' i
    have hw := hc' (1 - i)
    exact ((hA.mul hA).inv hp).smul
      (((hw.inner ℝ hw).smul hv).sub ((hv.inner ℝ hw).smul hw))
  · intro i
    simp only [joDual, real_inner_smul_right, inner_sub_right, ht, mul_zero, sub_zero]
  · intro i j
    rw [joDual, real_inner_smul_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, inv_mul_eq_div, div_eq_iff hp, jo_area_square]
    have hs : ⟪T 1, T 0⟫ = ⟪T 0, T 1⟫ := real_inner_comm _ _
    norm_num [T] at hs
    fin_cases i <;> fin_cases j <;> norm_num [hs] <;> ring

end RemovableSingularityLean.LocalGeometry
