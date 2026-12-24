/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapAreaCompare
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinate area density for the Jacobi equation

§2. The weight in the weak coordinate divergence
is the same Jacobian as for the local area formula.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- The area density of the patch with respect to the coordinate plane. -/
noncomputable abbrev joArea := gapJac

variable {X : Plane → Space} {x : Plane}

/-- The squared density is the two-dimensional Gram determinant. -/
theorem jo_area_square (X : Plane → Space) (x : Plane) :
    let T := fun i => D X x (e i)
    joArea X x * joArea X x =
      ⟪T 0, T 0⟫ * ⟪T 1, T 1⟫ - ⟪T 0, T 1⟫ * ⟪T 0, T 1⟫ := by
  intro T
  have he : joArea X x ^ 2 = (Matrix.gram ℝ T).det :=
    (D X x).toLinearMap.normDet_sq_eq_det_gram e
  rw [← sq, he, Matrix.det_fin_two]
  simp only [Matrix.gram_apply]
  rw [real_inner_comm (T 1) (T 0)]

/-- Area has one derivative at an immersion point of a C² chart. -/
theorem jo_area_smooth (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x)) :
    ContDiffAt ℝ 1 (joArea X) x := by
  let G := fun i j (y : Plane) => ⟪D X y (e i), D X y (e j)⟫
  have hd := hc.fderiv_right (m := 1) (by decide)
  have hg (i j) : ContDiffAt ℝ 1 (G i j) x :=
    (hd.clm_apply contDiffAt_const).inner ℝ (hd.clm_apply contDiffAt_const)
  have h : ContDiffAt ℝ 1 (fun y => joArea X y * joArea X y) x := by
    simp only [jo_area_square]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 0 1))
  have hs := h.sqrt (mul_ne_zero (gapJac_pos hi).ne' (gapJac_pos hi).ne')
  have he : (fun y => Real.sqrt (joArea X y * joArea X y)) = joArea X :=
    funext fun y => by rw [← sq, Real.sqrt_sq (gapJac_nonneg X y)]
  rwa [he] at hs

/-- Pairing with a dual frame recovers each coefficient of the
source velocity, hence the differential is injective. -/
theorem jo_dual_injective {T : Plane →L[ℝ] Space} {Y : Fin 2 → Space}
    (hd : ∀ i j, ⟪Y i, T (e j)⟫ = if i = j then 1 else 0) : Function.Injective T := by
  have hp (i : Fin 2) (v : Plane) : ⟪Y i, T v⟫ = ⟪e i, v⟫ := by
    conv_lhs => rw [← (e).sum_repr' v, map_sum, inner_sum]
    simp only [map_smul, real_inner_smul_right, hd, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  intro u v huv
  rw [← (e).sum_repr' u, ← (e).sum_repr' v]
  exact Finset.sum_congr rfl fun i _ => by rw [← hp, ← hp, huv]

end RemovableSingularityLean.LocalGeometry
