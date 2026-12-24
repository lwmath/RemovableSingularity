/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCoefficient
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import RemovableSingularityLean.OneSidedCurvature.HigherChangeFrame
import RemovableSingularityLean.OneSidedCurvature.HigherLocal
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularizing the radial coefficient

§7. For squared speed below t use the invariant
determinant root. Above 2t the coefficient is unchanged. This
regularization has the prescribed value on every critical level.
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

/-- The area factor does not depend on the orthonormal frame. -/
@[expose] noncomputable def radialFrameRoot (F : E3 → E3 → ℝ) (p : Data) : ℝ :=
  Real.sqrt (fluxFrameP F p).det

/-- Smooth interpolation through the critical levels for t > 0. -/
@[expose] noncomputable def radialCutA (F : E3 → E3 → ℝ) (N e : E3 → E3)
    (t : ℝ) (y : E3) : ℝ :=
  let ρ := radialFrameRoot F ((y,N y),fluxOrientedFrame (N y) (e y))
  let χ := smoothTransition (radialSpeed N y^2 / t - 1)
  ρ + χ * (radialA F N e y - ρ)

theorem radial_cut_value {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {N e : E3 → E3} {x : E3} (hx : x ∈ U) (hn : ‖N x‖ = 1)
    (he : ‖e x‖ = 1) (ht : ⟪N x,e x⟫ = 0) (t : ℝ) :
    L ≤ radialCutA F N e t x ∧ radialCutA F N e t x ≤ L⁻¹ := by
  obtain ⟨ho,hu⟩ := flux_oriented_frame hn he ht
  obtain ⟨_,_,hρ,hρ',_⟩ := radial_frame_bounds hL hf hell hx hn ho hu
  obtain ⟨ha,ha'⟩ := radial_A_bounds hL hf hell hx hn he ht
  let χ := smoothTransition (radialSpeed N x^2 / t - 1)
  let ρ := radialFrameRoot F ((x,N x),fluxOrientedFrame (N x) (e x))
  have h₀ : 0 ≤ χ := smoothTransition.nonneg _
  have h₁ : 0 ≤ 1 - χ := sub_nonneg.mpr (smoothTransition.le_one _)
  have h₂ : L ≤ ρ := hρ
  have h₃ : ρ ≤ L⁻¹ := hρ'
  change L ≤ ρ + χ * (radialA F N e x - ρ) ∧ ρ + χ * (radialA F N e x - ρ) ≤ L⁻¹
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₂ h₁,mul_le_mul_of_nonneg_left ha h₀]
  linarith only [mul_le_mul_of_nonneg_left h₃ h₁,mul_le_mul_of_nonneg_left ha' h₀]

theorem radial_frame_smooth {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {p : Data} (hx : p.1.1 ∈ U) (hn : ‖p.1.2‖ = 1) (ho : Orthonormal ℝ p.2)
    (ht : ∀ i, ⟪p.1.2,p.2 i⟫ = 0) :
    ContDiffAt ℝ 1 (radialFrameRoot F) p ∧ ContDiffAt ℝ 1 (radialFrameA F) p := by
  obtain ⟨_,hP,hρ,_,_⟩ := radial_frame_bounds hL hf hell hx hn ho ht
  have hd : 0 < (fluxFrameP F p).det := Real.sqrt_pos.mp (hL.trans_le hρ)
  have he : 0 < fluxFrameP F p 1 1 := hL.trans_le (by simpa [frameQuadratic] using! (hP 0 1).1)
  have hg := hf _ hx _ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hC : ContDiffAt ℝ 1 (fun z : Data => (joP F z.1,joH F z.1)) p :=
    (white_coefficients_smooth hg).comp p contDiffAt_fst
  have hv (i : Fin 2) : ContDiffAt ℝ 1 (fun z : Data => z.2 i) p :=
    (contDiffAt_apply ℝ (fun _ : Fin 2 => E3) i _).comp p contDiffAt_snd
  have hc (i j) : ContDiffAt ℝ 1 (fun z => fluxFrameP F z i j) p :=
    (hC.fst.clm_apply (hv i)).clm_apply (hv j)
  have hdet : ContDiffAt ℝ 1 (fun z => (fluxFrameP F z).det) p := by
    simp only [Matrix.det_fin_two]
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  exact ⟨hdet.sqrt hd.ne',hdet.div (hc 1 1) he.ne'⟩

theorem radial_data_smooth {n : E3 → E3} {x : E3}
    (hd : ContDiffAt ℝ 1 n x) (hp : svProj (n x) x ≠ 0) :
    ContDiffAt ℝ 1 (radialChartData n) x := by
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
  exact (hi.prodMk hd).prodMk hE

theorem radial_cut_extension {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3} {x : E3} {t : ℝ} (ht : 0 < t)
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hγ : ∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y)
    (hx : x ∈ S) (hxU : x ∈ U) (hx' : x ≠ 0) :
    ∃ b : E3 → ℝ, ContDiffAt ℝ 1 b x ∧ radialCutA F N e t =ᶠ[𝓝[S] x] b := by
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  let n := gapLocalNormal g
  have hnx : n x = N x := (hN.self_of_nhdsWithin hx).symm
  have hd : ContDiffAt ℝ 1 n x := (gap_local_normal_eventually hg).self_of_nhds.1
  have hnc : ‖n x‖ = 1 := by rw [hnx,(hn x hx).1]
  obtain ⟨E,hE,hE'⟩ := higher_local_frame hg
  let R := fun y => radialFrameRoot F ((y,n y),E y)
  have hR : ContDiffAt ℝ 1 R x :=
    (radial_frame_smooth hL hf hell (p := ((x,n x),E x)) hxU hnc
      hE'.self_of_nhds.2.1 hE'.self_of_nhds.2.2).1.comp (f := fun y => ((y,n y),E y))
      (g := radialFrameRoot F) x ((contDiffAt_id.prodMk hd).prodMk hE)
  have hreq : ∀ᶠ y in 𝓝[S] x,
      radialFrameRoot F ((y,N y),fluxOrientedFrame (N y) (e y)) = R y := by
    filter_upwards [self_mem_nhdsWithin,hN,mem_nhdsWithin_of_mem_nhds hE'] with y hy hyn he'
    obtain ⟨hu₁,hu₂⟩ := flux_oriented_frame (hn y hy).1 (he y hy).1 (he y hy).2
    have hny : n y = N y := hyn.symm
    have ht' (i) : ⟪N y,E y i⟫ = 0 := by rw [← hny]; exact he'.2.2 i
    obtain ⟨hQ,_,hA⟩ := higher_hessian_change (hn y hy).1 hu₁ hu₂ he'.2.1 ht' (F y)
    unfold R radialFrameRoot fluxFrameP
    dsimp only
    rw [hny,hA,higher_det_change hQ]
  have hi : ContDiffAt ℝ 1 (fun y : E3 => y) x := contDiffAt_id
  have hsq : ContDiffAt ℝ 1 (radialSpeedSq n) x :=
    contDiffAt_const.sub (((hi.inner ℝ hd).div (hi.norm ℝ hx')
      (norm_ne_zero_iff.mpr hx')).pow 2)
  have hse : ∀ᶠ y in 𝓝[S] x, radialSpeed N y^2 = radialSpeedSq n y := by
    filter_upwards [self_mem_nhdsWithin,hN,mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hx')]
      with y hy hyn hy'
    unfold radialSpeedSq n
    rw [(radial_speed_sq (n := N) hy' (hn y hy).1).2,hyn]
  rcases (show 0 ≤ radialSpeed N x from Real.sqrt_nonneg _).eq_or_lt with hz|hp
  · refine ⟨R,hR,?_⟩
    have h₀ : radialSpeedSq n x < t := by
      rw [← hse.self_of_nhdsWithin hx,← hz]
      simpa using ht
    filter_upwards [hreq,hse,mem_nhdsWithin_of_mem_nhds
      (hsq.continuousAt.eventually (gt_mem_nhds h₀))] with y hr hs' hy
    have hχ := smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      ((div_le_iff₀ ht).mpr (show radialSpeedSq n y ≤ 1*t by rw [one_mul]; exact le_of_lt hy)))
    simp only [radialCutA,hs',hχ,zero_mul,add_zero,hr]
  have hne : svProj (n x) x ≠ 0 := by
    rw [← norm_pos_iff,hnx,(radial_chart_eq (n := N) (e := e) hx' (hn x hx).1
      (he x hx).1 (he x hx).2 (hγ x hx) hp).1]
    exact mul_pos (norm_pos_iff.mpr hx') hp
  have hu : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1 := (gap_local_normal_eventually hg).mono fun _ h => h.2.1
  obtain ⟨ho,ht'⟩ := (radial_connection hu (hd.differentiableAt one_ne_zero) hne).2.1.self_of_nhds
  let a := radialFrameA F ∘ radialChartData n
  let χ := fun y => smoothTransition (radialSpeedSq n y / t - 1)
  have ha : ContDiffAt ℝ 1 a x :=
    (radial_frame_smooth hL hf hell (p := radialChartData n x) hxU hnc ho ht').2.comp x
      (radial_data_smooth hd hne)
  have hχ : ContDiffAt ℝ 1 χ x :=
    (smoothTransition.contDiffAt (n := 1)).comp x ((hsq.div_const t).sub contDiffAt_const)
  refine ⟨fun y => R y + χ y * (a y - R y),hR.add (hχ.mul (ha.sub hR)),?_⟩
  have hp' : 0 < radialSpeedSq n x := by
    rw [← hse.self_of_nhdsWithin hx]
    exact sq_pos_of_pos hp
  filter_upwards [hreq,hse,radial_chart_local hx' hc hx hn he hγ hp hN,hN,
    mem_nhdsWithin_of_mem_nhds (hsq.continuousAt.eventually (lt_mem_nhds hp'))]
    with y hr hs' hf' hyn hy
  have hy' : radialSpeed N y ≠ 0 := by
    intro hz
    have hh' : 0 < radialSpeedSq n y := hy
    rw [← hs',hz] at hh'
    norm_num at hh'
  have heq : radialA F N e y = a y := by
    have hny : n y = N y := hyn.symm
    rw [radialA,ite_eq_right hy']
    unfold a
    rw [Function.comp_apply,radialChartData,hny,hf']
    rfl
  simp only [radialCutA,hr,hs',heq,χ]

end RemovableSingularityLean.StableRemoval
