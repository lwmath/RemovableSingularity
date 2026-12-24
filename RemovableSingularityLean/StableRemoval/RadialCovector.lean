/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialRate
public import RemovableSingularityLean.IntrinsicFlux.FluxSpin
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# Rotation of a covector in the polar frame

§7. Multiplication by the squared speed leaves a first
power of the speed in the rotation term. The remaining estimate also
applies to ambient directions, allowing passage across critical levels.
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

/-- Local extension of the covector with its vanishing factor. -/
@[expose] noncomputable def radialChartCovector (n : E3 → E3) (B : Data → Cov)
    (y : E3) : Cov := radialSpeedSq n y • B (radialChartData n y)

private theorem radial_covector_scaled {r γ j u z m d k M : ℝ} {a b c : Cov}
    (hr : 0 ≤ r) (hk : 0 ≤ k) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hM : 0 ≤ M)
    (hj : |j| ≤ r) (hu : |u| ≤ k) (hm : r * γ * m = z - j * u)
    (ha : ‖a‖ ≤ M) (hb : ‖b - m • c‖ ≤ M*(1+k)) (hc : ‖c‖ ≤ M) :
    ‖r • (γ^2 • b + d • a) - (γ*z) • c‖ ≤ M * (|r*d| + 2*γ*r*(1+k)) := by
  have he : r • (γ^2 • b + d • a) - (γ*z) • c =
      (r*d) • a + (γ^2*r) • (b - m • c) - (γ*(j*u)) • c := by
    rw [show z = r * γ * m + j * u by linarith only [hm]]
    module
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have ha' : ‖(r*d) • a‖ ≤ |r*d| * M := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have ht : ‖(γ^2*r) • (b - m • c)‖ ≤ γ*r * (M*(1+k)) := by
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ γ^2*r by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_of_le_one hγ hγ' (by decide)) hr)
      hb (norm_nonneg _) (by positivity)
  have hv : ‖(γ*(j*u)) • c‖ ≤ γ*(r*k) * M := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hγ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hj hu (abs_nonneg _) hr) hγ)
      hc (norm_nonneg _) (mul_nonneg hγ (mul_nonneg hr hk))
  linarith only [ha',ht,hv,show 0 ≤ M*γ*r by positivity]

theorem radial_covector_rate {n : E3 → E3} {B : Data → Cov} {x w : E3} {M : ℝ}
    (hB : ContDiff ℝ ∞ B) (ha : ‖B (radialChartData n x)‖ ≤ M)
    (hb : ‖D B (radialChartData n x)‖ ≤ M)
    (hx : x ≠ 0) (hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hd : DifferentiableAt ℝ n x)
    (hp : svProj (n x) x ≠ 0) (hγ : ‖svProj (n x) x‖ = ‖x‖ * radialSpeed n x)
    (hw : ‖w‖ = 1) :
    let p := radialChartData n x
    let γ := radialSpeed n x
    DifferentiableAt ℝ (radialChartCovector n B) x ∧ ‖fluxAngularD B p‖ ≤ M ∧
      ‖‖x‖ • D (radialChartCovector n B) x w -
        (γ * ⟪w,radialChart n 1 x⟫) • fluxAngularD B p‖ ≤
      M * (|‖x‖ * D (radialSpeedSq n) x w| + 2*γ*‖x‖*(1+‖D n x w‖)) := by
  intro p γ
  let E := radialChart n
  let H := B ∘ radialChartData n
  let m := ⟪D (E 0) x w,E 1 x⟫
  obtain ⟨hq,hspin,hm⟩ := radial_velocity hn hd hp
  have hM := (norm_nonneg _).trans ha
  have ho := (radial_connection hn hd hp).2.1.self_of_nhds.1
  have hn' := hn.self_of_nhds
  have hc : DifferentiableAt ℝ B p := hB.differentiable (by simp) p
  have hH : DifferentiableAt ℝ H x := hc.comp (f := radialChartData n) x hq
  have ht : ‖fluxAngularD B p‖ ≤ M := by
    rw [flux_angular_D_spin hB]
    exact ((D B p).le_of_opNorm_le hb (fluxSpin p)).trans
      (mul_le_of_le_one_right hM hspin)
  obtain ⟨hrot,hrem⟩ := hm w hw
  rw [hγ] at hrot
  have hrate : ‖D H x w - m • fluxAngularD B p‖ ≤ M*(1+‖D n x w‖) := by
    unfold H
    rw [fderiv_comp (f := radialChartData n) x hc hq,ContinuousLinearMap.comp_apply,flux_angular_D_spin hB]
    have h := ((D B p).le_of_opNorm_le hb
      (D (radialChartData n) x w - m • fluxSpin p)).trans (mul_le_mul_of_nonneg_left hrem hM)
    rw [map_sub,map_smul] at h
    exact h
  have hj : |⟪x,n x⟫| ≤ ‖x‖ := by simpa only [hn',mul_one] using abs_real_inner_le_norm x (n x)
  have hv : |⟪D n x w,E 1 x⟫| ≤ ‖D n x w‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [show ‖E 1 x‖ = 1 from ho.1 1,mul_one]
  have h₀ : 0 ≤ γ := Real.sqrt_nonneg _
  have h₁ : γ ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hs := (radial_speed_derivative (w := 0) hx hd (inner_zero_right _)).1
  refine ⟨hs.smul hH,ht,?_⟩
  rw [show radialChartCovector n B = fun y => radialSpeedSq n y • H y from rfl,
    fderiv_fun_smul hs hH,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    show radialSpeedSq n x = γ ^ 2 from (radial_speed_sq (n := n) hx hn').2.symm]
  exact radial_covector_scaled (norm_nonneg x) (norm_nonneg _) h₀ h₁ hM hj hv hrot ha hrate ht

end RemovableSingularityLean.StableRemoval
