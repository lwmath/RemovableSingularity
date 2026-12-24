/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOAreaBase
public import RemovableSingularityLean.Weights.BandCommonList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobian of the vertical projection in a cube

§6. Factor out the physical area scale squared.
The bound only uses the slope at the atom.
-/

public section

namespace RemovableSingularityLean.Weights

open LocalGeometry OneSidedCurvature Metric
open scoped RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem band_cube_jacobian {S : Set E3} {c e : E3} {j : Plane →ₗᵢ[ℝ] E3}
    {a L t ε : ℝ} {y : Plane} {u : ℝ → Plane → ℝ} (h : bandCommonList S c e a L j u)
    (ht : t ∈ bandAtoms S c e L) (hy : y ∈ ball 0 1)
    (hε : ‖fderiv ℝ (u t) y‖ ≤ ε) :
    let X := fun z => c + a • (j z + u t z • e)
    a^2 ≤ joArea X y ∧ joArea X y ≤ a^2 * (1 + ε^2) := by
  intro X
  let v := fderiv ℝ (u t) y
  let G := fun i => v (b i)
  have hc := (h.2.2.2.2.2.2.1 t ht).1.1 y hy
  have hd := ((j.toContinuousLinearMap.hasFDerivAt.fun_add
    ((hc.differentiableAt (by decide)).hasFDerivAt.smul_const e)).const_smul a).const_add c
  have hv (z : Plane) : fderiv ℝ X y z = a • (j z + v z • e) := DFunLike.congr_fun hd.fderiv z
  have hj (z : Plane) : ⟪e,j z⟫ = 0 := (h.2.1 _).mpr ⟨z,rfl⟩
  have HI (i k : Fin 2) :
      ⟪fderiv ℝ X y (b i),fderiv ℝ X y (b k)⟫ =
        a^2*((if i = k then 1 else 0)+G i * G k) := by
    rw [hv,hv,real_inner_smul_left,real_inner_smul_right,inner_add_left,
      inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,h.1,
      hj,real_inner_comm e _,hj,j.inner_map_map,orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal]
    unfold G
    ring
  have hs : joArea X y ^ 2 = (a^2)^2 * (1 + G 0 ^ 2 + G 1 ^ 2) := by
    have H := jo_area_square X y
    dsimp only at H
    rw [sq,H,HI,HI,HI]
    norm_num
    ring
  have hG (i) : G i ^ 2 ≤ ε^2 := by
    have hu := v.le_opNorm (b i)
    rw [(EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i,mul_one,Real.norm_eq_abs] at hu
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu.trans hε) 2
  have hpos : 0 ≤ joArea X y := gapJac_nonneg _ _
  constructor
  · rw [← sq_le_sq₀ (by positivity) hpos,hs]
    exact le_mul_of_one_le_right (by positivity) (by linarith only [sq_nonneg (G 0),sq_nonneg (G 1)])
  rw [← sq_le_sq₀ hpos (by positivity),hs,mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [hG 0,hG 1,sq_nonneg (ε^2)])
    (by positivity)

end RemovableSingularityLean.Weights
