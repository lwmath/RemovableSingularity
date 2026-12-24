/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCovector
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity of the weighted covector through critical levels

§7. At a critical point the squared speed is at its
minimum. Its differential vanishes, and the frame derivative terms
retain a factor of the speed.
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
open NormedSpace Asymptotics

theorem radial_projection_norm {n : E3 → E3} {x : E3}
    (hx : x ≠ 0) (hn : ‖n x‖ = 1) :
    ‖svProj (n x) x‖ = ‖x‖ * radialSpeed n x := by
  have hr := norm_ne_zero_iff.mpr hx
  have hγ : 0 ≤ radialSpeed n x := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq,mul_pow,(radial_speed_sq (n := n) hx hn).2]
  change ⟪x - ⟪n x,x⟫ • n x,x - ⟪n x,x⟫ • n x⟫ = _
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hn,real_inner_comm (n x) x,norm_smul,Real.norm_eq_abs,mul_one,sq_abs]
  field_simp
  ring

private theorem radial_covector_regular {n : E3 → E3} {B : Data → Cov} {x : E3}
    (hB : ContDiff ℝ ∞ B) (hd : ContDiffAt ℝ 1 n x)
    (hs : ContDiffAt ℝ 1 (radialSpeedSq n) x) (hp : svProj (n x) x ≠ 0) :
    ContDiffAt ℝ 1 (radialChartCovector n B) x := by
  have hi : ContDiffAt ℝ 1 (fun y : E3 => y) x := contDiffAt_id
  have hz : ContDiffAt ℝ 1 (fun y => svProj (n y) y) x :=
    hi.sub ((hd.inner ℝ hi).smul hd)
  have he : ContDiffAt ℝ 1 (radialChart n 0) x :=
    ((hz.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul hz
  have hE : ContDiffAt ℝ 1 (fun y i => radialChart n i y) x := by
    refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i
    · exact he
    exact (tubeCrossL.contDiff.contDiffAt.comp x hd).clm_apply he
  have hp' : ContDiffAt ℝ 1 (radialChartData n) x := (hi.prodMk hd).prodMk hE
  exact hs.smul ((hB.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.comp x hp')

theorem radial_covector_critical {n : E3 → E3} {B : Data → Cov} {x : E3}
    {M : ℝ} (hb : ∀ p : Data, ((0,p.1.2),p.2) ∈ fluxFrames → ‖B p‖ ≤ M ∧ ‖D B p‖ ≤ M)
    (hx : x ≠ 0)
    (hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1)
    (hs : ContDiffAt ℝ 1 (radialSpeedSq n) x) (hp : svProj (n x) x = 0) :
    radialSpeed n x = 0 ∧ D (radialSpeedSq n) x = 0 ∧
      HasFDerivAt (radialChartCovector n B) (0 : E3 →L[ℝ] Cov) x := by
  have hg := radial_projection_norm (n := n) hx hn.self_of_nhds
  rw [hp,norm_zero,eq_comm,mul_eq_zero] at hg
  have h₀ := hg.resolve_left (norm_ne_zero_iff.mpr hx)
  have h₁ : radialSpeedSq n x = 0 := by
    rw [show radialSpeedSq n x = radialSpeed n x^2 from
      (radial_speed_sq (n := n) hx hn.self_of_nhds).2.symm,h₀]
    norm_num
  have h₂ : D (radialSpeedSq n) x = 0 := by
    apply IsLocalMin.fderiv_eq_zero
    filter_upwards [hn,eventually_ne_nhds hx] with y hy hy'
    exact h₁.le.trans ((sq_nonneg _).trans_eq (radial_speed_sq (n := n) hy' hy).2)
  refine ⟨h₀,h₂,?_⟩
  have hsmall := (hs.differentiableAt one_ne_zero).hasFDerivAt.isLittleO
  simp only [h₂,h₁,zero_apply,sub_zero] at hsmall
  apply HasFDerivAt.of_isLittleO
  simp only [radialChartCovector,h₁,zero_smul,zero_apply,sub_zero]
  refine IsBigO.trans_isLittleO (IsBigO.of_bound M ?_) hsmall
  filter_upwards [hn,eventually_ne_nhds hx] with y hy hy'
  by_cases h : svProj (n y) y = 0
  · have hγ := radial_projection_norm (n := n) hy' hy
    rw [h,norm_zero,eq_comm,mul_eq_zero] at hγ
    rw [show radialSpeedSq n y = radialSpeed n y^2 from (radial_speed_sq (n := n) hy' hy).2.symm,
      hγ.resolve_left (norm_ne_zero_iff.mpr hy')]
    simp
  have ht : ⟪n y,normalize (svProj (n y) y)⟫ = 0 := by
    rw [NormedSpace.normalize,real_inner_smul_right,tube_proj_tangent hy,mul_zero]
  obtain ⟨ho,hu⟩ := flux_oriented_frame hy (norm_normalize h) ht
  have hb' : ‖B (radialChartData n y)‖ ≤ M :=
    (hb (radialChartData n y) (flux_frames_mem (by simp) hy ho hu)).1
  rw [norm_smul,mul_comm M]
  exact mul_le_mul_of_nonneg_left hb' (norm_nonneg _)

private theorem radial_covector_opnorm {n : E3 → E3} {B : Data → Cov} {x : E3}
    {M : ℝ} (hB : ContDiff ℝ ∞ B) (hM : 0 ≤ M)
    (hb : ∀ p : Data, ((0,p.1.2),p.2) ∈ fluxFrames → ‖B p‖ ≤ M ∧ ‖D B p‖ ≤ M)
    (hx : x ≠ 0)
    (hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hd : ContDiffAt ℝ 1 n x)
    (hs : ContDiffAt ℝ 1 (radialSpeedSq n) x) :
    let γ := radialSpeed n x
    ‖D (radialChartCovector n B) x‖ ≤
      M * (‖x‖ * ‖D (radialSpeedSq n) x‖ + 2*γ*‖x‖*(1+‖D n x‖) + γ) / ‖x‖ := by
  intro γ
  have hγ : 0 ≤ γ := Real.sqrt_nonneg _
  by_cases hp : svProj (n x) x = 0
  · rw [(radial_covector_critical hb hx hn hs hp).2.2.fderiv,norm_zero]
    positivity
  have hn' := hn.self_of_nhds
  have hd' := hd.differentiableAt one_ne_zero
  obtain ⟨ho,hu⟩ := (radial_connection hn hd' hp).2.1.self_of_nhds
  let p := radialChartData n x
  obtain ⟨ha,hb'⟩ := hb p (flux_frames_mem (by simp) hn' ho hu)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw => ?_
  obtain ⟨_,hspin,hrem⟩ := radial_covector_rate hB ha hb' hx hn hd' hp
    (radial_projection_norm (n := n) hx hn') hw
  have h₀ : |⟪w,radialChart n 1 x⟫| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hw,show ‖radialChart n 1 x‖ = 1 from ho.1 1,one_mul]
  have h₁ : ‖(γ * ⟪w,radialChart n 1 x⟫) • fluxAngularD B p‖ ≤ M*γ := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hγ,mul_comm M]
    exact mul_le_mul (mul_le_of_le_one_right hγ h₀) hspin (norm_nonneg _) hγ
  have h₂ : |‖x‖ * D (radialSpeedSq n) x w| ≤ ‖x‖ * ‖D (radialSpeedSq n) x‖ := by
    rw [abs_mul,abs_of_nonneg (norm_nonneg _),← Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [hw,mul_one] using (D (radialSpeedSq n) x).le_opNorm w
  have h₃ : ‖D n x w‖ ≤ ‖D n x‖ := by
    simpa only [hw,mul_one] using (D n x).le_opNorm w
  have hh : ‖D (radialChartCovector n B) x w‖ * ‖x‖ =
      ‖‖x‖ • D (radialChartCovector n B) x w‖ := by
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg x),mul_comm]
  rw [le_div_iff₀ (norm_pos_iff.mpr hx),hh,mul_add M _ γ]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (hrem.trans ?_) h₁)
  exact mul_le_mul_of_nonneg_left (add_le_add h₂
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₃) (by positivity))) hM

theorem radial_covector_c1 {n : E3 → E3} {B : Data → Cov} {x : E3}
    {M : ℝ} (hB : ContDiff ℝ ∞ B) (hM : 0 ≤ M)
    (hb : ∀ p : Data, ((0,p.1.2),p.2) ∈ fluxFrames → ‖B p‖ ≤ M ∧ ‖D B p‖ ≤ M)
    (hx : x ≠ 0)
    (hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hd : ContDiffAt ℝ 1 n x) :
    ContDiffAt ℝ 1 (radialChartCovector n B) x := by
  have hi : ContDiffAt ℝ 1 (fun y : E3 => y) x := contDiffAt_id
  have hs : ContDiffAt ℝ 1 (radialSpeedSq n) x :=
    contDiffAt_const.sub (((hi.inner ℝ hd).div (hi.norm ℝ hx) (norm_ne_zero_iff.mpr hx)).pow 2)
  have he : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℝ (radialChartCovector n B) y ∧
        ContinuousAt (D (radialChartCovector n B)) y := by
    filter_upwards [eventually_ne_nhds hx,hn.eventually_nhds,
      hd.eventually (by simp),hs.eventually (by simp)] with y hy' hyn hyd hys
    by_cases hp : svProj (n y) y = 0
    · obtain ⟨h₀,h₁,h₂⟩ := radial_covector_critical hb hy' hyn hys hp
      refine ⟨h₂.differentiableAt,?_⟩
      rw [ContinuousAt,h₂.fderiv]
      let F := fun z => M * (‖z‖ * ‖D (radialSpeedSq n) z‖ +
        2*radialSpeed n z*‖z‖*(1+‖D n z‖) + radialSpeed n z) / ‖z‖
      have hF : ContinuousAt F y := by
        have hg : ContinuousAt (radialSpeed n) y := hys.continuousAt.sqrt
        have ha := hyd.continuousAt_fderiv one_ne_zero
        have hb' := hys.continuousAt_fderiv one_ne_zero
        have hh := norm_ne_zero_iff.mpr hy'
        unfold F
        fun_prop
      have ht : Tendsto F (𝓝 y) (𝓝 0) := by
        simpa only [F,h₀,h₁,norm_zero,mul_zero,zero_mul,add_zero,zero_div] using hF.tendsto
      have hh : ∀ᶠ z in 𝓝 y, ‖D (radialChartCovector n B) z‖ ≤ F z := by
        filter_upwards [eventually_ne_nhds hy',hyn.eventually_nhds,
          hyd.eventually (by simp),hys.eventually (by simp)] with z hz' hzn hzd hzs
        exact radial_covector_opnorm hB hM hb hz' hzn hzd hzs
      exact squeeze_zero_norm' hh ht
    have h := radial_covector_regular hB hyd hys hp
    exact ⟨h.differentiableAt one_ne_zero,h.continuousAt_fderiv one_ne_zero⟩
  obtain ⟨s,hs',ho,hx'⟩ := _root_.mem_nhds_iff.mp he
  exact contDiffAt_one_iff.mpr ⟨_,s,ho.mem_nhds hx',
    fun _ hy => (hs' hy).2.continuousWithinAt,fun _ hy => (hs' hy).1.hasFDerivAt⟩

end RemovableSingularityLean.StableRemoval
