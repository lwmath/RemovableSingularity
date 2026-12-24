/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialHeight
public import RemovableSingularityLean.StableRemoval.RadialVelocity
import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scaled derivative of the angular correction

§7. The derivative in the rotation direction is −P₀₁/P₁₁.
Multiplication by γ² cancels the inverse speed in the connection.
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

private theorem radial_product_bound {r h k γ j m z u d b B c M : ℝ} (hr : 0 ≤ r)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hM : 0 ≤ M)
    (hj : |j| ≤ r) (hu : |u| ≤ k) (hm : r * γ * m = z - j * u)
    (hd : |r*d| ≤ 2*(h^2 + r*k)) (hb : |b + m*c| ≤ M*(1+k))
    (hB : |B| ≤ M) (hc : |c| ≤ M) :
    |r*(γ^2*b+B*d) + γ*c*z| ≤ 4*M*(h^2+r*k+r) := by
  have he : r*(γ^2*b+B*d) + γ*c*z =
      B*(r*d) + γ^2*r*(b + m*c) + c*γ*(j*u) := by
    rw [show z = r * γ * m + j * u by linarith only [hm]]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have ha : |B*(r*d)| ≤ M * (2*(h^2+r*k)) := by
    rw [abs_mul]
    exact mul_le_mul hB hd (abs_nonneg _) hM
  have ht : |γ^2*r*(b+m*c)| ≤ r * (M*(1+k)) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ γ^2*r by positivity)]
    exact mul_le_mul (mul_le_of_le_one_left hr (pow_le_one₀ hγ hγ')) hb (abs_nonneg _) hr
  have hv : |c*γ*(j*u)| ≤ M * (r*k) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hγ]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hγ').trans hc)
      (mul_le_mul hj hu (abs_nonneg _) hr) (by positivity) hM
  linarith only [ha,ht,hv,mul_nonneg hM (sq_nonneg h),mul_nonneg hM hr]

theorem radial_chart_derivative {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {n : E3 → E3} {x : E3} {M : ℝ} (hM : 0 < M)
    (hb : ∀ p ∈ fluxFrames, ContDiffAt ℝ 1 (fluxFrameRatio F) p ∧
      |fluxFrameRatio F p| ≤ M ∧ ‖D (fluxFrameRatio F) p‖ ≤ M)
    (hx : x ≠ 0) (hr : ‖x‖ < 1/8) (hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1)
    (hd : DifferentiableAt ℝ n x) (hp : svProj (n x) x ≠ 0)
    (hγ : ‖svProj (n x) x‖ = ‖x‖ * radialSpeed n x)
    {w : E3} (hw : ‖w‖ = 1) (ht : ⟪n x,w⟫ = 0) :
    let E := radialChart n
    let P := fluxFrameP F (radialChartData n x)
    let G := fun y => radialSpeedSq n y * fluxFrameRatio F (radialChartData n y)
    DifferentiableAt ℝ G x ∧
      |‖x‖ * D G x w + radialSpeed n x * (P 0 1/P 1 1) * ⟪w,E 1 x⟫| ≤
        4*M*((⟪x,n x⟫ / ‖x‖)^2 + ‖x‖*‖D n x w‖ + ‖x‖) := by
  intro E P G
  let p := radialChartData n x
  let B := fluxFrameRatio F ∘ radialChartData n
  let m := ⟪D (E 0) x w,E 1 x⟫
  obtain ⟨hq,hspin,hm⟩ := radial_velocity hn hd hp
  obtain ⟨ho,hu⟩ := (radial_connection hn hd hp).2.1.self_of_nhds
  have hn' := hn.self_of_nhds
  have hx' : x ∈ closedBall (0:E3) (1/2) :=
    mem_closedBall_zero_iff.mpr (by linarith only [hr])
  have hxU : x ∈ U := mem_ball_zero_iff.mpr (by linarith only [hr])
  obtain ⟨hC,hB,hB'⟩ := hb p (flux_frames_mem hx' hn' ho hu)
  have hc := hC.differentiableAt one_ne_zero
  have hdb : DifferentiableAt ℝ B x := hc.comp (f := radialChartData n) x hq
  obtain ⟨h₁,h₂,_⟩ := radial_frame_bounds hL hf hell hxU hn' ho hu
  have hs : D (fluxFrameRatio F) p (fluxSpin p) = -(P 0 1/P 1 1) :=
    flux_ratio_spin hL hn' ho hu h₁ h₂ hc
  have ha : |P 0 1/P 1 1| ≤ M := by
    have h := (D (fluxFrameRatio F) p).le_of_opNorm_le hB' (fluxSpin p)
    rw [hs,Real.norm_eq_abs,abs_neg] at h
    exact h.trans (mul_le_of_le_one_right hM.le hspin)
  obtain ⟨hrot,hrem⟩ := hm w hw
  rw [hγ] at hrot
  have hrate : |D B x w + m*(P 0 1/P 1 1)| ≤ M*(1+‖D n x w‖) := by
    have h := ((D (fluxFrameRatio F) p).le_of_opNorm_le hB'
      (D (radialChartData n) x w - m • fluxSpin p)).trans
        (mul_le_mul_of_nonneg_left hrem hM.le)
    rw [map_sub,map_smul,hs,smul_eq_mul,mul_neg,sub_neg_eq_add,Real.norm_eq_abs] at h
    unfold B
    rw [fderiv_comp (f := radialChartData n) x hc hq,ContinuousLinearMap.comp_apply]
    exact h
  have hj : |⟪x,n x⟫| ≤ ‖x‖ := by simpa only [hn',mul_one] using abs_real_inner_le_norm x (n x)
  have hv : |⟪D n x w,E 1 x⟫| ≤ ‖D n x w‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [show ‖E 1 x‖ = 1 from ho.1 1,mul_one]
  have h₀ : 0 ≤ radialSpeed n x := Real.sqrt_nonneg _
  have h₃ : radialSpeed n x ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hs' := (radial_speed_derivative hx hd ht).1
  refine ⟨hs'.mul hdb,?_⟩
  have hg : G = fun y => radialSpeedSq n y * B y := rfl
  rw [hg,fderiv_fun_mul hs' hdb,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    show radialSpeedSq n x = radialSpeed n x ^ 2 from (radial_speed_sq hx hn').2.symm]
  exact radial_product_bound (norm_nonneg x) h₀ h₃ hM.le hj hv hrot
    (radial_speed_bound hx hn' hd ht hw) hrate hB ha

end RemovableSingularityLean.StableRemoval
