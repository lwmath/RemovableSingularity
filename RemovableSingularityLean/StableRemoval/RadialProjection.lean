/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialPhysical
import RemovableSingularityLean.LocalGeometry.ChartHorizontalReverse
import RemovableSingularityLean.LocalGeometry.ChartHessian
import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applying the vertical Hessian to the leading radial field

§7. The same vector error controls the radial component
of X and the difference between PX and aR, including at a critical
point of the radius.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}

/-- The leading term of X after differentiating the ratio in the polar frame. -/
@[expose] noncomputable def radialLeading (F : E3 → E3 → ℝ) (N e : E3 → E3) (x : E3) :=
  let E := fluxOrientedFrame (N x) (e x)
  let P := frameHessian (F x) (N x) E
  radialSpeed N x • (E 0 - (P 0 1 / P 1 1) • E 1)

private theorem radial_projected_identity {F : E3 → E3 → ℝ} {N e : E3 → E3} {x : E3}
    (hx : x ≠ 0) (hn : ‖N x‖ = 1) (he : ‖e x‖ = 1) (ht : ⟪N x,e x⟫ = 0)
    (hγ : radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    {L : ℝ} (hL : 0 < L)
    (hp : let P := frameHessian (F x) (N x) (fluxOrientedFrame (N x) (e x))
      P.IsSymm ∧ frameElliptic L L⁻¹ P) :
    ⟪e x,radialLeading F N e x⟫ = radialSpeed N x ∧
    ∀ z, ⟪N x,z⟫ = 0 → joP F (x,N x) z (radialLeading F N e x) =
      radialA F N e x * ⟪z, ‖x‖⁻¹ • svProj (N x) x⟫ := by
  let E := fluxOrientedFrame (N x) (e x)
  let P := frameHessian (F x) (N x) E
  let u := E 0 - (P 0 1 / P 1 1) • E 1
  obtain ⟨ho,hu⟩ := flux_oriented_frame hn he ht
  have hr : ‖x‖⁻¹ • svProj (N x) x = radialSpeed N x • E 0 := by
    have h := congrArg (tubeCrossL (N x)) hγ
    rw [map_smul,map_smul,tubeCrossL_apply,tubeCrossL_apply,tubeCross_cross,tubeCross_cross,
      ht,zero_smul,real_inner_self_eq_norm_sq,hn,one_pow,one_smul,one_smul,zero_sub,
      smul_neg,smul_neg,← neg_sub x _,neg_inj] at h
    change ‖x‖⁻¹ • (x - ⟪N x,x⟫ • N x) = _
    rw [← h,smul_comm,inv_smul_smul₀ (norm_ne_zero_iff.mpr hx)]
    rfl
  constructor
  · change ⟪E 0,radialSpeed N x • u⟫ = _
    unfold u
    rw [real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,ho.1 0,
      real_inner_smul_right,ho.2 (by decide : (0:Fin 2) ≠ 1),mul_zero,sub_zero,one_pow,mul_one]
  intro z hz
  have hu' (i) : joP F (x,N x) (E i) u = if i = 0 then P.det / P 1 1 else 0 := by
    unfold u
    rw [map_sub,map_smul,smul_eq_mul]
    exact (radial_ratio_frame hL hp.1 hp.2 0).2.2.2.2 i
  have hz' : joP F (x,N x) z u = ⟪z,E 0⟫ * (P.det / P 1 1) := by
    have h : (∑ i, ⟪z,E i⟫ • E i) = z := jo_tangent_expansion hn ho hu hz
    conv_lhs => rw [← h]
    rw [Fin.sum_univ_two,map_add,add_apply]
    simp [hu']
  change joP F (x,N x) z (radialSpeed N x • u) = _
  rw [hr,map_smul,smul_eq_mul,hz',real_inner_smul_right]
  by_cases h : radialSpeed N x = 0
  · simp [h]
  rw [show radialA F N e x = P.det / P 1 1 by simp [radialA,h,P,E]]
  ring

theorem radial_projected_point {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3} {x : E3} {B : ℝ}
    (hx : x ∈ P₀) (hn : ‖N x‖ = 1) (he : ‖e x‖ = 1) (ht : ⟪N x,e x⟫ = 0)
    (hγ : radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    (hX : ‖radialX F S N e x - radialLeading F N e x‖ ≤ B) :
    |⟪e x,radialX F S N e x⟫ - radialSpeed N x| ≤ L⁻¹ * B ∧
      ∀ z, ⟪N x,z⟫ = 0 →
        |joP F (x,N x) z (radialX F S N e x) -
          radialA F N e x * ⟪z, ‖x‖⁻¹ • svProj (N x) x⟫| ≤ L⁻¹ * B * ‖z‖ := by
  have hg := hf _ hx.1 _ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hb := (hell _ hx.1 _ hn).2.1
  have hP : ‖joP F (x,N x)‖ ≤ L⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (inv_nonneg.mpr hL.le) fun v hv =>
      ContinuousLinearMap.opNorm_le_of_unit_norm (inv_nonneg.mpr hL.le) fun w hw => ?_
    have hu (i : Fin 3) : ‖![v,w,w] i‖ = 1 := by
      fin_cases i <;> first | exact hv | exact hw
    have h := (ordered_mixed_of_mixed_derivatives_bounded hg hb _ hu).2.2.2.2.1
    rw [iteratedFDeriv_two_apply] at h
    change ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,N x) (0,v) (0,w)‖ ≤ L⁻¹ at h
    rw [← chart_vertical_hessian (hg.of_le (by decide))] at h
    exact h
  obtain ⟨ho,hu⟩ := flux_oriented_frame hn he ht
  obtain ⟨hp,hb',_⟩ := radial_frame_bounds hL hf hell hx.1 hn ho hu
  obtain ⟨h₁,h₂⟩ := radial_projected_identity (F := F) (N := N) (e := e) (x := x)
    hx.2 hn he ht hγ hL ⟨hp,hb'⟩
  let V := radialX F S N e x - radialLeading F N e x
  constructor
  · rw [← h₁,← inner_sub_right]
    refine (abs_real_inner_le_norm (e x) V).trans ?_
    rw [he,one_mul]
    exact hX.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hX)
      (one_le_inv₀ hL |>.mpr hL'))
  intro z hz
  rw [← h₂ z hz,← map_sub,← Real.norm_eq_abs,mul_right_comm L⁻¹]
  exact ((joP F (x,N x) z).le_of_opNorm_le
    ((joP F (x,N x)).le_of_opNorm_le hP z) V).trans (mul_le_mul_of_nonneg_left hX (by positivity))

end RemovableSingularityLean.StableRemoval
