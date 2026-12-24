/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCutValue
public import RemovableSingularityLean.StableRemoval.RadialCovectorC1
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bound for the transition layer

§7. The derivative of the squared speed along xᵀ is
proportional to the squared speed. This cancels the scale of the
transition and permits a dominated limit at the critical levels.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "D" => fderiv ℝ
local notation "Cov" => E3 →L[ℝ] ℝ
open Real

theorem radial_switch_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℝ, |(z+1) * deriv smoothTransition z| ≤ B := by
  have hc : Continuous (fun z : ℝ => (z+1) * deriv smoothTransition z) :=
    (continuous_id.add continuous_const).mul
      ((smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  let B := max 1 C
  have hB : 0 < B := one_pos.trans_le (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro z
  by_cases h : z ∈ Icc (0:ℝ) 1
  · rw [← Real.norm_eq_abs]
    exact (hC z h).trans (le_max_right _ _)
  have hz : deriv smoothTransition z = 0 := by
    rcases lt_or_ge z 0 with hz|hz
    · have he : smoothTransition =ᶠ[𝓝 z] fun _ => 0 :=
        (gt_mem_nhds hz : ∀ᶠ y in 𝓝 z, y < 0).mono fun _ hy => smoothTransition.zero_of_nonpos hy.le
      rw [he.deriv_eq,deriv_const]
    have hz' : 1 < z := lt_of_not_ge (fun h' => h ⟨hz,h'⟩)
    have he : smoothTransition =ᶠ[𝓝 z] fun _ => 1 :=
      (lt_mem_nhds hz' : ∀ᶠ y in 𝓝 z, 1 < y).mono fun _ hy => smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq,deriv_const]
  rw [hz,mul_zero,abs_zero]
  exact hB.le

private theorem radial_speed_radial {n : E3 → E3} {x w : E3}
    (hx : x ≠ 0) (hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hd : DifferentiableAt ℝ n x)
    (ht : ⟪n x,w⟫ = 0) (hw : ‖w‖ = 1) :
    let γ := radialSpeed n x
    |‖x‖ * γ * D (radialSpeedSq n) x w| ≤
      γ^2 * (2 * (1 + ‖x‖ * ‖D n x w‖)) := by
  intro γ
  have hγ : 0 ≤ γ := Real.sqrt_nonneg _
  have hn' := hn.self_of_nhds
  have hr := norm_pos_iff.mpr hx
  have hdn : ⟪n x,D n x w⟫ = 0 := by
    have hc : (fun y => ⟪n y,n y⟫) =ᶠ[𝓝 x] Function.const E3 (1 : ℝ) := by
      filter_upwards [hn] with y hy
      rw [real_inner_self_eq_norm_sq,hy,one_pow,Function.const_apply]
    have h := fderiv_inner_apply ℝ hd hd w
    rw [hc.fderiv_eq,fderiv_const,real_inner_comm (n x)] at h
    change (0:ℝ) = _ at h
    linarith only [h]
  have proj (z : E3) (hz : ⟪n x,z⟫ = 0) : |⟪x,z⟫| ≤ ‖x‖ * γ * ‖z‖ := by
    have he : ⟪svProj (n x) x,z⟫ = ⟪x,z⟫ := by
      change ⟪x - ⟪n x,x⟫ • n x,z⟫ = _
      rw [inner_sub_left,real_inner_smul_left,hz,mul_zero,sub_zero]
    rw [← he,← radial_projection_norm (n := n) hx hn']
    exact abs_real_inner_le_norm _ _
  have ha := (radial_speed_sq (n := n) hx hn').1
  have hv : |⟪x,w⟫/‖x‖| ≤ γ := by
    rw [abs_div,abs_of_nonneg hr.le,div_le_iff₀ hr,mul_comm γ]
    simpa only [hw,mul_one] using proj _ ht
  have h₁ : |(⟪x,n x⟫/‖x‖)^2 * (⟪x,w⟫/‖x‖)| ≤ γ := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)).trans hv
  have h₂ : |(⟪x,n x⟫/‖x‖) * ⟪x,D n x w⟫| ≤ ‖x‖ * γ * ‖D n x w‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (proj _ hdn)
  rw [mul_comm ‖x‖ γ,mul_assoc,(radial_speed_derivative hx hd ht).2,
    abs_mul,abs_of_nonneg hγ,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add h₁ h₂)) (by norm_num : (0:ℝ) ≤ 2)) hγ).trans_eq ?_
  ring

theorem radial_switch_rate {n : E3 → E3} {x w : E3} {t B : ℝ}
    (hb : ∀ z : ℝ, |(z+1) * deriv smoothTransition z| ≤ B)
    (hx : x ≠ 0) (hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hd : DifferentiableAt ℝ n x)
    (ht : ⟪n x,w⟫ = 0) (hw : ‖w‖ = 1) :
    let χ := fun y => smoothTransition (radialSpeedSq n y/t - 1)
    DifferentiableAt ℝ χ x ∧
      |‖x‖ * radialSpeed n x * D χ x w| ≤
        B * (2 * (1 + ‖x‖ * ‖D n x w‖)) := by
  intro χ
  let z := radialSpeedSq n x/t - 1
  have hd' := (radial_speed_derivative hx hd ht).1
  have hc : HasFDerivAt χ (deriv smoothTransition z • (t⁻¹ • D (radialSpeedSq n) x)) x := by
    have h := (hd'.hasFDerivAt.const_mul t⁻¹).sub_const 1
    have he : χ = smoothTransition ∘ (fun y => t⁻¹ * radialSpeedSq n y - 1) := by
      funext y
      simp only [χ,Function.comp_apply,div_eq_inv_mul]
    rw [he]
    exact ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero z).hasDerivAt
      |>.comp_hasFDerivAt_of_eq _ h (by simp only [z,div_eq_inv_mul])
  refine ⟨hc.differentiableAt,?_⟩
  have hz : |deriv smoothTransition z * t⁻¹| * radialSpeed n x^2 ≤ B := by
    rw [← abs_of_nonneg (sq_nonneg (radialSpeed n x)),← abs_mul,mul_assoc,
      (radial_speed_sq (n := n) hx hn.self_of_nhds).2]
    have h : t⁻¹ * radialSpeedSq n x = z+1 := by simp only [z,div_eq_inv_mul,sub_add_cancel]
    change |deriv smoothTransition z * (t⁻¹ * radialSpeedSq n x)| ≤ B
    rw [h,mul_comm]
    exact hb _
  rw [hc.fderiv,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    show ‖x‖ * radialSpeed n x * (deriv smoothTransition z * (t⁻¹ * D (radialSpeedSq n) x w)) =
       (deriv smoothTransition z * t⁻¹) * (‖x‖ * radialSpeed n x * D (radialSpeedSq n) x w)
      by ring,abs_mul]
  refine (mul_le_mul_of_nonneg_left (radial_speed_radial hx hn hd ht hw) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz (by positivity)

end RemovableSingularityLean.StableRemoval
