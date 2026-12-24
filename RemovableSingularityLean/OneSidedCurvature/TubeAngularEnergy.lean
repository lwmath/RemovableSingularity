/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAngularControl
import RemovableSingularityLean.OneSidedCurvature.TubeEnergyRows
import RemovableSingularityLean.LocalGeometry.TangentProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Energy gap of the three projected components

§4. In ambient coordinates the frame has a third row
in direction N. It contributes a nonnegative term in addition to
the angular row. We use only the lower bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry FiniteGenus RemovalCriteria Metric
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ

private theorem tube_angular_square {l C d t f h : ℝ} (hl : 0 < l) (hC : 0 < C)
    (hd : 0 ≤ d) (hrow : d ≤ C * (t + f + |h|)) :
    l / (3 * C ^ 2) * d ^ 2 - l * (f ^ 2 + h ^ 2) ≤ l * t ^ 2 := by
  have hs : (t + f + |h|) ^ 2 ≤ 3 * (t ^ 2 + f ^ 2 + h ^ 2) := by
    nlinarith only [sq_nonneg (t - f),sq_nonneg (f - |h|),
      sq_nonneg (t - |h|),sq_abs h]
  have hsq := pow_le_pow_left₀ hd hrow 2
  rw [mul_pow] at hsq
  rw [sub_le_iff_le_add,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 3 * C ^ 2)]
  have he := mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg C))) hl.le
  exact he.trans_eq (by ring)

theorem tube_angular_energy {l C d f h : ℝ} {n N : E3}
    {L : E3 →L[ℝ] E3} {P : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hl : 0 < l) (hC : 0 < C) (hN : ‖N‖ = 1) (hd : 0 ≤ d)
    (hv : svProj N n ≠ 0) (htan : ∀ t, ⟪n,L t⟫ = 0)
    (hell : ∀ v, ⟪n,v⟫ = 0 → l * ‖v‖ ^ 2 ≤ P v v)
    (hrow : ∀ T : E3, ‖T‖ = 1 → ⟪n,T⟫ = 0 → ⟪N,T⟫ = 0 →
      d ≤ C * (‖L T‖ + f + |h|)) :
    let u := ‖svProj N n‖⁻¹ • svProj N n
    l / (3 * C ^ 2) * d ^ 2 - l * (f ^ 2 + h ^ 2) ≤
      (∑ i, P (L (b₃ i)) (L (b₃ i))) - P (L u) (L u) := by
  intro u
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hv
  have hNu : ⟪N,u⟫ = 0 := by
    unfold u
    rw [real_inner_smul_right,tube_proj_tangent hN, mul_zero]
  obtain ⟨T,hT,hNT,ho⟩ := tube_row_frame hN hu hNu
  have hut : ⟪u,T⟫ = 0 := ho.2 (show (0 : Fin 3) ≠ 1 by decide)
  have hnT : ⟪n,T⟫ = 0 := by
    have hh : ⟪svProj N n,T⟫ = 0 :=
      (mul_eq_zero.mp ((real_inner_smul_left _ _ _).symm.trans hut)).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.mpr hv))
    change ⟪n - ⟪N,n⟫ • N,T⟫ = 0 at hh
    rwa [inner_sub_left,real_inner_smul_left,hNT,mul_zero,sub_zero] at hh
  have h₀ : 0 ≤ P (L N) (L N) := (show 0 ≤ l * ‖L N‖ ^ 2 by positivity).trans
    (hell _ (htan N))
  refine le_trans ?_ (tube_energy_rows L hu hT hN hut ((real_inner_comm _ _).trans hNu)
    ((real_inner_comm _ _).trans hNT) h₀)
  refine le_trans ?_ (hell _ (htan T))
  exact tube_angular_square hl hC hd (hrow T hT hnT hNT)

theorem tube_angular_zero {l C d f h : ℝ} {n N : E3}
    {L : E3 →L[ℝ] E3} {P : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hl : 0 < l) (hC : 0 < C) (hN : ‖N‖ = 1) (hd : 0 ≤ d)
    (hv : svProj N n = 0) (htan : ∀ t, ⟪n,L t⟫ = 0)
    (hell : ∀ v, ⟪n,v⟫ = 0 → l * ‖v‖ ^ 2 ≤ P v v)
    (hrow : ∀ T : E3, ‖T‖ = 1 → ⟪n,T⟫ = 0 → ⟪N,T⟫ = 0 →
      d ≤ C * (‖L T‖ + f + |h|)) :
    l / (3 * C ^ 2) * d ^ 2 - l * (f ^ 2 + h ^ 2) ≤
      ∑ i, P (L (b₃ i)) (L (b₃ i)) := by
  obtain ⟨i,_,hi,_⟩ := exists_tangent_frame hN
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let u := i (e 0)
  have hu : ‖u‖ = 1 := (i.norm_map _).trans (e.orthonormal.1 _)
  have hNu : ⟪N,u⟫ = 0 := hi _
  obtain ⟨T,hT,hNT,ho⟩ := tube_row_frame hN hu hNu
  have hut : ⟪u,T⟫ = 0 := ho.2 (show (0 : Fin 3) ≠ 1 by decide)
  have hnT : ⟪n,T⟫ = 0 := by
    have hh : ⟪svProj N n,T⟫ = 0 := by rw [hv,inner_zero_left]
    change ⟪n - ⟪N,n⟫ • N,T⟫ = 0 at hh
    rwa [inner_sub_left,real_inner_smul_left,hNT,mul_zero,sub_zero] at hh
  have h₀ (z : E3) : 0 ≤ P (L z) (L z) := (show 0 ≤ l * ‖L z‖ ^ 2 by positivity).trans
    (hell _ (htan z))
  exact (tube_angular_square hl hC hd (hrow T hT hnT hNT)).trans
    ((hell _ (htan T)).trans ((tube_energy_rows L hu hT hN hut ((real_inner_comm _ _).trans hNu)
      ((real_inner_comm _ _).trans hNT) (h₀ N)).trans (sub_le_self _ (h₀ u))))

end RemovableSingularityLean.OneSidedCurvature
