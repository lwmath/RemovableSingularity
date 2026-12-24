/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCutRate
import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the smoothed radial derivatives

§7. The angular speed of the moving frame can diverge
at a critical level. Multiplication by the length of the projected
radial vector removes the singular factor before differentiation
of the scalar weight is estimated.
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

private theorem radial_frame_rate {n : E3 → E3} {x w : E3} {M : ℝ} {a : Data → ℝ}
    (hM : 0 < M) (ha : DifferentiableAt ℝ a (radialChartData n x))
    (hb : ‖D a (radialChartData n x)‖ ≤ M)
    (hx : x ≠ 0) (hr : ‖x‖ ≤ 1) (hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1)
    (hd : DifferentiableAt ℝ n x) (hp : svProj (n x) x ≠ 0) (hw : ‖w‖ = 1)
    (ht : ⟪w,radialChart n 1 x⟫ = 0) :
    |‖x‖ * radialSpeed n x * D (a ∘ radialChartData n) x w| ≤
      2*M * (1 + ‖x‖ * ‖D n x w‖) := by
  let m := ⟪D (radialChart n 0) x w,radialChart n 1 x⟫
  let p := radialChartData n x
  obtain ⟨hq,hspin,hm⟩ := radial_velocity hn hd hp
  obtain ⟨hrot,hrem⟩ := hm w hw
  rw [ht,zero_sub,radial_projection_norm (n := n) hx hn.self_of_nhds] at hrot
  have h₀ : 0 ≤ radialSpeed n x := Real.sqrt_nonneg _
  have h₁ : radialSpeed n x ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hj : |⟪x,n x⟫| ≤ ‖x‖ := by
    simpa only [hn.self_of_nhds,mul_one] using abs_real_inner_le_norm x (n x)
  have he : ‖radialChart n 1 x‖ = 1 := (radial_connection hn hd hp).2.1.self_of_nhds.1.1 1
  have hdn : |⟪D n x w,radialChart n 1 x⟫| ≤ ‖D n x w‖ := by
    simpa only [he,mul_one] using abs_real_inner_le_norm (D n x w) (radialChart n 1 x)
  have hₘ : |‖x‖ * radialSpeed n x * m| ≤ ‖x‖ * ‖D n x w‖ := by
    unfold m
    rw [hrot,abs_neg,abs_mul]
    exact mul_le_mul hj hdn (abs_nonneg _) (norm_nonneg _)
  have hs : |D a p (fluxSpin p)| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact ((D a p).le_of_opNorm_le hb _).trans (mul_le_of_le_one_right hM.le hspin)
  have h : |D (a ∘ radialChartData n) x w - m * D a p (fluxSpin p)| ≤ M*(1+‖D n x w‖) := by
    have hu := ((D a p).le_of_opNorm_le hb
      (D (radialChartData n) x w - m • fluxSpin p)).trans
        (mul_le_mul_of_nonneg_left hrem hM.le)
    rw [map_sub,map_smul,smul_eq_mul,Real.norm_eq_abs] at hu
    rw [fderiv_comp (f := radialChartData n) x ha hq,ContinuousLinearMap.comp_apply]
    exact hu
  let b := D (a ∘ radialChartData n) x w
  let c := D a p (fluxSpin p)
  let s := ‖x‖ * radialSpeed n x
  have hs' : 0 ≤ s := mul_nonneg (norm_nonneg _) h₀
  have hs'' : s ≤ ‖x‖ := mul_le_of_le_one_right (norm_nonneg _) h₁
  change |s * b| ≤ _
  rw [show s*b = s*(b-m*c) + s*m*c by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul s,abs_mul (s*m),abs_of_nonneg hs']
  have ht' := mul_le_mul hs'' h (abs_nonneg _) (norm_nonneg _)
  have ht'' := mul_le_mul hₘ hs (abs_nonneg _) (by positivity)
  refine (add_le_add ht' ht'').trans ?_
  linarith only [mul_le_mul_of_nonneg_left hr hM.le,hM]

private theorem radial_cut_algebra {z b χ d e r a M K L : ℝ}
    (hχ : 0 ≤ χ) (hχ' : χ ≤ 1)
    (hr : |r| ≤ L) (ha : |a| ≤ L)
    (hb : |b| ≤ 2*M*z) (hd : |d| ≤ 2*M*z) (he : |e| ≤ K*(2*z)) :
    |b + (χ*(d-b) + (a-r)*e)| ≤ (2*M + 4*L*K)*z := by
  rw [show b + (χ*(d-b) + (a-r)*e) = (1-χ)*b + χ*d + (a-r)*e by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hχ,abs_of_nonneg (sub_nonneg.mpr hχ')]
  have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hχ')
  have h₂ := mul_le_mul_of_nonneg_left hd hχ
  have h₃ := mul_le_mul ((abs_sub _ _).trans (add_le_add ha hr)) he (abs_nonneg _)
    (add_nonneg ((abs_nonneg _).trans ha) ((abs_nonneg _).trans hr))
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

theorem radial_cut_derivative {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set E3} {N e : E3 → E3}, embedded_surface S →
      ContinuousOn N S → (∀ y ∈ S, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0) →
      (∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y) →
      ∀ x ∈ S, x ≠ 0 → ‖x‖ < 1/8 → ∀ t : ℝ,
        |⟪gapBaseGradient S (radialCutA F N e t) x,svProj (N x) x⟫| ≤
          C * (1 + ‖x‖ * gapBaseCurvature S x) := by
  obtain ⟨K,hK,hk⟩ := radial_switch_bound
  obtain ⟨M₀,hM₀,hm⟩ := radial_coefficient_bound hL hf (fun y hy n hn => (hell y hy n hn).2.2)
  have hc' : ContinuousOn (D (radialFrameRoot F)) fluxFrames := by
    intro p hp
    have hu : p.1.1 ∈ U :=
      closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hp.1.1.1.1
    have h := radial_frame_smooth hL hf hell (p := p) hu
      (mem_sphere_zero_iff_norm.mp hp.1.1.1.2) hp.1.2 hp.2
    exact (h.1.continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨M₁,hM₁⟩ := flux_frames_compact.exists_bound_of_continuousOn hc'
  let M := max M₀ M₁
  have hM : 0 < M := hM₀.trans_le (le_max_left _ _)
  let C := 2*M + 4*L⁻¹*K
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro S N e hs hc hn he hγ x hx hx' hr t
  have hκ := gapBaseCurvature_nonneg S x
  have hdir := radial_direction (hn x hx).1 (he x hx).2 (hγ x hx)
  rcases (show 0 ≤ radialSpeed N x from Real.sqrt_nonneg _).eq_or_lt with hz|hp
  · rw [hdir,← hz,zero_smul,inner_zero_right,abs_zero]
    positivity
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  let n := gapLocalNormal g
  let E := fluxOrientedFrame (N x) (e x)
  let p := radialChartData n x
  let a := radialFrameA F ∘ radialChartData n
  let ρ := radialFrameRoot F ∘ radialChartData n
  let χ := fun y => smoothTransition (radialSpeedSq n y/t - 1)
  let b := fun y => ρ y + χ y * (a y - ρ y)
  let w := E 0
  let s := ‖x‖ * radialSpeed n x
  have hnx : n x = N x := (hN.self_of_nhdsWithin hx).symm
  have hu : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1 := (gap_local_normal_eventually hg).mono fun _ h => h.2.1
  have hd : DifferentiableAt ℝ n x :=
    (gap_local_normal_eventually hg).self_of_nhds.1.differentiableAt one_ne_zero
  have hs' : radialSpeed n x = radialSpeed N x := by simp only [radialSpeed,hnx]
  have hne : svProj (n x) x ≠ 0 := by
    rw [← norm_pos_iff,radial_projection_norm (n := n) hx' hu.self_of_nhds,hs']
    exact mul_pos (norm_pos_iff.mpr hx') hp
  have he' := radial_chart_local hx' hc hx hn he hγ hp hN
  have hE : (fun i => radialChart n i x) = E := he'.self_of_nhdsWithin hx
  have hP : p = ((x,N x),E) := by unfold p radialChartData; rw [hnx,hE]
  have hxU : x ∈ U := mem_ball_zero_iff.mpr (by linarith only [hr])
  have hr' : x ∈ closedBall (0:E3) (1/2) := mem_closedBall_zero_iff.mpr (by linarith only [hr])
  obtain ⟨ho,ht⟩ := flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
  have hp' : p ∈ fluxFrames := by
    rw [hP]
    exact flux_frames_mem hr' (hn x hx).1 ho ht
  have htw : ⟪n x,w⟫ = 0 := by rw [hnx]; exact ht 0
  have hw : ‖w‖ = 1 := ho.1 0
  have hv : ⟪w,radialChart n 1 x⟫ = 0 := by
    rw [show radialChart n 1 x = E 1 from congrFun hE 1]
    exact ho.2 (by decide : (0:Fin 2) ≠ 1)
  have h₀ : DifferentiableAt ℝ (radialFrameRoot F) p := by
    rw [hP]
    exact (radial_frame_smooth hL hf hell (p := ((x,N x),E)) hxU (hn x hx).1 ho ht).1.differentiableAt one_ne_zero
  have h₁ := (hm p hp').1.differentiableAt one_ne_zero
  have hq := (radial_velocity hu hd hne).1
  have ha : DifferentiableAt ℝ a x := h₁.comp (f := radialChartData n) x hq
  have hρ : DifferentiableAt ℝ ρ x := h₀.comp (f := radialChartData n) x hq
  obtain ⟨hχ,hχ'⟩ := radial_switch_rate (t := t) hk hx' hu hd htw hw
  have hρ' := radial_frame_rate hM h₀ ((hM₁ p hp').trans (le_max_right _ _)) hx'
    (mem_ball_zero_iff.mp hxU).le hu hd hne hw hv
  have ha' := radial_frame_rate hM h₁ ((hm p hp').2.1.trans (le_max_left _ _)) hx'
    (mem_ball_zero_iff.mp hxU).le hu hd hne hw hv
  have hb : DifferentiableAt ℝ b x := hρ.add (hχ.mul (ha.sub hρ))
  have heq : radialCutA F N e t =ᶠ[𝓝[S] x] b := by
    have hcont : ContinuousWithinAt (radialSpeed N) S x :=
      (continuousWithinAt_const.sub
        (((continuousWithinAt_id.inner (𝕜 := ℝ) (hc x hx)).div
          continuousAt_id.norm.continuousWithinAt (norm_ne_zero_iff.mpr hx')).pow 2)).sqrt
    filter_upwards [self_mem_nhdsWithin,he',hN,hcont.eventually (lt_mem_nhds hp),
      mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hx')] with y hy hyE hyN hyp hny
    have hrq : radialChartData n y = ((y,N y),fluxOrientedFrame (N y) (e y)) := by
      unfold radialChartData
      rw [show n y = N y from hyN.symm,hyE]
    have hsq : radialSpeed N y^2 = radialSpeedSq n y := by
      unfold radialSpeedSq n
      rw [(radial_speed_sq (n := N) hny (hn y hy).1).2,hyN]
    have haz : radialA F N e y = a y := by
      rw [radialA,ite_eq_right (show 0 < radialSpeed N y from hyp).ne']
      unfold a
      rw [Function.comp_apply,hrq]
      rfl
    simp only [radialCutA,haz,hsq,b,χ,ρ,Function.comp_apply,hrq]
  have hgrad : ⟪gapBaseGradient S (radialCutA F N e t) x,w⟫ = D b x w :=
    radial_gradient_apply hs hx hg htw (hb.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      heq (heq.self_of_nhdsWithin hx))
  have hg' : ⟪gapBaseGradient S (radialCutA F N e t) x,svProj (N x) x⟫ = s * D b x w := by
    rw [hdir,real_inner_smul_right,real_inner_smul_right,← hgrad]
    unfold s
    rw [hs',show w = e x from rfl]
    ring
  have hρb : |ρ x| ≤ L⁻¹ := by
    obtain ⟨_,_,_,hr₀,_⟩ := radial_frame_bounds hL hf hell hxU (hn x hx).1 ho ht
    change |radialFrameRoot F p| ≤ _
    have hpos : 0 ≤ radialFrameRoot F ((x,N x),E) := Real.sqrt_nonneg _
    rw [hP,abs_of_nonneg hpos]
    exact hr₀
  have hab : |a x| ≤ L⁻¹ := by
    have h := radial_A_bounds hL hf hell hxU (hn x hx).1 (he x hx).1 (he x hx).2
    rw [radialA,ite_eq_right hp.ne'] at h
    change |radialFrameA F p| ≤ _
    have hpos : 0 < radialFrameA F ((x,N x),E) := hL.trans_le h.1
    rw [hP,abs_of_pos hpos]
    exact h.2
  have heq' : s * D b x w = s * D ρ x w +
      (χ x * (s * D a x w - s * D ρ x w) + (a x - ρ x) * (s * D χ x w)) := by
    have hsub : DifferentiableAt ℝ (fun y => a y - ρ y) x := ha.sub hρ
    have hmul : DifferentiableAt ℝ (fun y => χ y * (a y - ρ y)) x := hχ.mul hsub
    unfold b
    rw [fderiv_fun_add hρ hmul,fderiv_fun_mul hχ hsub,fderiv_fun_sub ha hρ]
    simp only [add_apply,smul_apply,sub_apply,smul_eq_mul]
    ring
  rw [hg',heq']
  refine (radial_cut_algebra (smoothTransition.nonneg _) (smoothTransition.le_one _)
    hρb hab hρ' ha' hχ').trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (flux_normal_bound hs hx hg htw hw) (norm_nonneg _))) hC.le

end RemovableSingularityLean.StableRemoval
