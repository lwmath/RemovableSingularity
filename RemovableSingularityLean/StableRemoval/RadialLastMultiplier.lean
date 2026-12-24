/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialLastDensity
public import RemovableSingularityLean.Weights.BandCubeGeometry
public import RemovableSingularityLean.Weights.BandMomentRareCore
import RemovableSingularityLean.Weights.BandMomentMixedMeasure
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.Weights.BandSwitchTensor
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import RemovableSingularityLean.FiniteGenus.DirectionLocalFrame
import RemovableSingularityLean.LocalGeometry.JOTangent
import RemovableSingularityLean.OneSidedCurvature.HigherChangeFrame
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An even ambient multiplier for the corrected last measure

§7. Normalize the normal off the unit sphere. The auxiliary
frame computes only the determinant, so a smooth local frame may replace
it. The transverse vector need never be divided by its length. Restrict
the position argument by a smooth cutoff equal to one on the last bands.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Real
open NormedSpace (normalize normalize_eq_self_of_norm_eq_one norm_normalize)
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights FiniteGenus
open scoped ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "Data" => E3 × E3 × E3

private noncomputable def radialLastRho (F : E3 → E3 → ℝ) (x n : E3) : ℝ :=
  let E := Classical.epsilon (fun E : Fin 2 → E3 => Orthonormal ℝ E ∧ ∀ i, ⟪n,E i⟫ = 0)
  √(frameHessian (F x) n E).det

private theorem radial_last_rho_eq (F : E3 → E3 → ℝ) (x : E3) {n : E3} {E : Fin 2 → E3}
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ E) (ht : ∀ i, ⟪n,E i⟫ = 0) :
    radialLastRho F x n = √(frameHessian (F x) n E).det := by
  obtain ⟨ho,hu⟩ := Classical.epsilon_spec (jo_patch_frame hn)
  obtain ⟨hQ,_,hA⟩ := higher_hessian_change hn he ht ho hu (F x)
  simp only [radialLastRho,hA,higher_det_change hQ]

private noncomputable def radialLastAmbient (F : E3 → E3 → ℝ) : Data → ℝ :=
  let n := fun p : Data => normalize p.2.2
  let v := fun p : Data => tubeCross (n p) p.2.1
  radialCorrection (fun p => ‖v p‖^2)
    (fun p => joP F (p.1,n p) (v p) (v p) / radialLastRho F p.1 (n p))

private theorem radial_last_even {F : E3 → E3 → ℝ}
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (x v : E3) {n : E3} (hn : ‖n‖ = 1) :
    radialLastAmbient F (x,v,-n) = radialLastAmbient F (x,v,n) := by
  obtain ⟨E,he,ht⟩ := jo_patch_frame hn
  have hn' : ‖-n‖ = 1 := (norm_neg n).trans hn
  have ht' (i) : ⟪-n,E i⟫ = 0 := by rw [inner_neg_left,ht,neg_zero]
  have hH : fderiv ℝ (fderiv ℝ (F x)) (-n) = fderiv ℝ (fderiv ℝ (F x)) n :=
    tube_hessian_even (hh x) n
  have hρ : radialLastRho F x (-n) = radialLastRho F x n := by
    rw [radial_last_rho_eq F x hn' he ht',radial_last_rho_eq F x hn he ht]
    simp only [frameHessian,hH]
  have hcross : tubeCross (-n) v = -tubeCross n v := by
    rw [← tubeCrossL_apply,map_neg,neg_apply,tubeCrossL_apply]
  simp only [radialLastAmbient,radialCorrection,normalize_eq_self_of_norm_eq_one hn',
    normalize_eq_self_of_norm_eq_one hn,hρ,hcross,norm_neg,joP,hH,
    map_neg,neg_apply,neg_neg]

variable {F : E3 → E3 → ℝ} {L : ℝ}
  (hL : 0 < L)
  (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
  (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
    (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
    ∀ w : E3, ⟪n, w⟫ = 0 →
      L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)

include hL hf hell

private theorem radial_last_ambient_c1 {p : Data} (hx : p.1 ∈ U) (hn : ‖p.2.2‖ = 1) :
    ContDiffAt ℝ 1 (radialLastAmbient F) p := by
  let n := fun y : Data => normalize y.2.2
  let v := fun y : Data => tubeCross (n y) y.2.1
  let d := fun y => ‖v y‖^2
  let q := fun y : Data => joP F (y.1,n y) (v y) (v y) / radialLastRho F y.1 (n y)
  obtain ⟨i,hi,hi'⟩ := direction_local_frame hn
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let E := fun (y : Data) (k : Fin 2) => i y.2.2 (b k)
  let A := fun y : Data => frameHessian (F y.1) (n y) (E y)
  have hc : ContDiffAt ℝ 1 (fun y : Data => y.2.2) p := contDiffAt_snd.snd
  have hf₀ : ∀ᶠ y in 𝓝 p, Orthonormal ℝ (E y) ∧ ∀ k, ⟪n y,E y k⟫ = 0 := by
    filter_upwards [hc.continuousAt.eventually hi'] with y hy
    obtain ⟨j,hj,hplane⟩ := hy
    have hE : E y = j ∘ b := by unfold E; rw [hj]; rfl
    rw [hE]
    exact ⟨b.orthonormal.comp_linearIsometry j,fun k => (hplane _).mpr ⟨b k,rfl⟩⟩
  have hE : ContDiffAt ℝ 1 E p :=
    contDiffAt_pi.mpr fun _ => (hi.comp p hc).clm_apply contDiffAt_const
  have hn₀ := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hc' : ContDiffAt ℝ 1 n p :=
    ((hc.norm ℝ hn₀).inv (norm_ne_zero_iff.mpr hn₀)).smul hc
  have hnear : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 1 d y ∧ ContDiffAt ℝ 1 q y ∧
      0 ≤ d y ∧ L/L⁻¹ * d y ≤ q y ∧ q y ≤ L⁻¹/L * d y := by
    filter_upwards [continuousAt_fst.eventually (isOpen_ball.mem_nhds hx),
      hc.continuousAt.eventually_ne hn₀,hc'.eventually (by simp),hE.eventually (by simp),
      hf₀.eventually_nhds,(hc.continuousAt.eventually_ne hn₀).eventually_nhds]
      with y hy hy₀ hyc hyE hy' hy₁
    have hu : ‖n y‖ = 1 := norm_normalize hy₀
    have hv : ContDiffAt ℝ 1 v y :=
      ((tubeCrossL.contDiff.contDiffAt.comp y hyc).clm_apply contDiffAt_snd.fst)
    have ht : ⟪n y,v y⟫ = 0 := by
      unfold v
      rw [real_inner_comm]
      simp [EuclideanSpace.inner_eq_star_dotProduct,tubeCross]
    obtain ⟨ho,horth⟩ := hy'.self_of_nhds
    obtain ⟨_,_,hρ,hρ',hb⟩ := radial_frame_bounds hL hf hell hy hu ho horth
    obtain ⟨h₁,h₂⟩ := hb _ ht
    have hρ₀ : 0 < √(A y).det := hL.trans_le hρ
    have hF := hf _ hy _ (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
    have hA' : ContDiffAt ℝ 1 (joP F) (y.1,n y) := (white_coefficients_smooth hF).fst
    have hA : ContDiffAt ℝ 1 (fun z : Data => joP F (z.1,n z)) y :=
      hA'.comp (f := fun z : Data => (z.1,n z)) y (contDiffAt_fst.prodMk hyc)
    have hP (k l) : ContDiffAt ℝ 1 (fun z => A z k l) y :=
      (hA.clm_apply (contDiffAt_pi.mp hyE k)).clm_apply (contDiffAt_pi.mp hyE l)
    have hd : ContDiffAt ℝ 1 (fun z => (A z).det) y := by
      simp only [Matrix.det_fin_two]
      exact ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))
    have hr : ContDiffAt ℝ 1 (fun z : Data => radialLastRho F z.1 (n z)) y := by
      refine (hd.sqrt (sqrt_pos.mp hρ₀).ne').congr_of_eventuallyEq ?_
      filter_upwards [hy',hy₁] with z hz hz'
      exact radial_last_rho_eq F _ (norm_normalize hz') hz.1 hz.2
    have heq : radialLastRho F y.1 (n y) = √(A y).det := radial_last_rho_eq F _ hu ho horth
    refine ⟨hv.norm_sq ℝ,((hA.clm_apply hv).clm_apply hv).div hr
      (heq.trans_ne hρ₀.ne'),sq_nonneg _,?_,?_⟩
    · unfold q
      rw [heq,div_mul_eq_mul_div]
      exact div_le_div₀ ((mul_nonneg hL.le (sq_nonneg _)).trans h₁) h₁ hρ₀ hρ'
    unfold q
    rw [heq,div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) h₂ hL hρ
  obtain ⟨s,hsub,ho,hs⟩ := _root_.mem_nhds_iff.mp hnear
  have hq : ContDiffOn ℝ 1 (radialCorrection d q) s :=
    radial_correction_c1 ho (div_pos hL (inv_pos.mpr hL))
      (fun _ hy => (hsub hy).1.contDiffWithinAt)
      (fun _ hy => (hsub hy).2.1.contDiffWithinAt) (fun _ hy => (hsub hy).2.2)
  exact hq.contDiffAt (ho.mem_nhds hs)

private theorem radial_last_ambient_eq {x : E3} {N e : E3 → E3}
    (hx : x ∈ U) (hx₀ : x ≠ 0) (hn : ‖N x‖ = 1)
    (he : ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x) :
    radialLastAmbient F (x,‖x‖⁻¹ • x,N x) = radialG F N e x := by
  let u := fluxOrientedFrame (N x) (e x)
  let A := frameHessian (F x) (N x) u
  obtain ⟨ho,hu⟩ := flux_oriented_frame hn he.1 he.2
  obtain ⟨hA,hb,_⟩ := radial_frame_bounds hL hf hell hx hn ho hu
  have hv : tubeCross (N x) (‖x‖⁻¹ • x) = radialSpeed N x • u 1 := by
    rw [← tubeCrossL_apply,map_smul,tubeCrossL_apply,← hγ,smul_comm,
      inv_smul_smul₀ (norm_ne_zero_iff.mpr hx₀)]
    rfl
  have hd : ‖radialSpeed N x • u 1‖^2 = radialSpeed N x^2 := by
    rw [norm_smul,ho.1 1,mul_one,Real.norm_eq_abs,sq_abs]
  have hq : joP F (x,N x) (radialSpeed N x • u 1) (radialSpeed N x • u 1) =
      radialSpeed N x^2 * A 1 1 := by
    simp only [map_smul,smul_apply,smul_eq_mul,sq,mul_assoc]
    rfl
  simp only [radialLastAmbient,radialCorrection,normalize_eq_self_of_norm_eq_one hn,
    hv,hd,hq,radial_last_rho_eq F x hn ho hu]
  exact (radial_ratio_frame hL hA hb (radialSpeed N x)).2.2.1

private theorem radial_last_profile
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z) :
    ∃ (G : Data → ℝ) (A : ℝ), 0 < A ∧
      (∀ x : E3, ‖x‖ < 1 → ∀ v n : E3, ‖v‖ = 1 → ‖n‖ = 1 →
        ContDiffAt ℝ 1 G (x,v,n) ∧ |G (x,v,n)| ≤ A ∧ ‖fderiv ℝ G (x,v,n)‖ ≤ A ∧
        G (x,v,-n) = G (x,v,n)) ∧
      ∀ {S : Set E3} {N e : E3 → E3}, embedded_surface S → ContinuousOn N S →
      (∀ x ∈ S, euclideanUnitNormal S x (N x)) → ∀ x ∈ S, x ≠ 0 → ‖x‖ ≤ 1/2 →
      (‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0) →
      radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x →
        G (x,‖x‖⁻¹ • x,gapBaseNormal S x x) = radialG F N e x := by
  let ψ : ContDiffBump (0 : E3) := ⟨1/2,3/4,by norm_num,by norm_num⟩
  let cut := fun x => ψ x • x
  have hcut : ContDiff ℝ 1 cut := ψ.contDiff.smul contDiff_id
  have hcut' (x : E3) : cut x ∈ U := by
    rw [mem_ball_zero_iff]
    by_cases h : ‖x‖ < 3/4
    · unfold cut
      rw [norm_smul,Real.norm_of_nonneg ψ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) ψ.le_one).trans_lt
        (h.trans (by norm_num))
    have hz : ψ x = 0 := ψ.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp h)
    simp [cut,hz]
  let G := fun p : Data => radialLastAmbient F (cut p.1,p.2)
  let K := closedBall (0 : E3) 1 ×ˢ (sphere (0 : E3) 1 ×ˢ sphere (0 : E3) 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have hg (p) (hp : p ∈ K) : ContDiffAt ℝ 1 G p :=
    (radial_last_ambient_c1 hL hf hell (p := (cut p.1,p.2)) (hcut' p.1)
      (mem_sphere_zero_iff_norm.mp hp.2.2)).comp (f := fun y : Data => (cut y.1,y.2)) p
        ((hcut.contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd)
  have hc : ContinuousOn G K := fun p hp => (hg p hp).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ G) K :=
    fun p hp => ((hg p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hd
  refine ⟨G,max 1 (max B D),zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro x hx v n hv hn
    have hp : (x,v,n) ∈ K := ⟨mem_closedBall_zero_iff.mpr hx.le,
      mem_sphere_zero_iff_norm.mpr hv,mem_sphere_zero_iff_norm.mpr hn⟩
    exact ⟨hg _ hp,(hB _ hp).trans (le_max_of_le_right (le_max_left _ _)),
      (hD _ hp).trans (le_max_of_le_right (le_max_right _ _)),radial_last_even hh (cut x) v hn⟩
  intro S N e hs hcN hn x hx hx₀ hsmall he hγ
  obtain ⟨g,hg',hN⟩ := flux_normal_chart hs hx (hcN x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  have heq : cut x = x := by
    have hy : ψ x = 1 := ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hsmall)
    rw [show cut x = ψ x • x from rfl,hy,one_smul]
  have hU : x ∈ U := by simpa only [heq] using hcut' x
  have hn' := (hn x hx).1
  have hG := radial_last_ambient_eq (N := N) (e := e) hL hf hell hU hx₀ hn' he hγ
  have hn₀ := hN.self_of_nhdsWithin hx
  change radialLastAmbient F (cut x,‖x‖⁻¹ • x,gapBaseNormal S x x) = _
  rw [heq]
  rcases tube_local_shape hs hx hg' with h|h
  · rw [h.1,← hn₀]
    exact hG
  rw [h.1,← hn₀,radial_last_even hh _ _ hn']
  exact hG

/-- The factor 1/m is included in the even multiplier. Its uniform bound
is chosen before the averaging width, the step size or the last mass. -/
theorem radial_last_cube_multiplier
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {θ m : ℝ}, |θ| ≤ 1 → L/2 ≤ m → m ≤ L⁻¹ →
    ∃ q : E3 × E3 × E3 → ℝ,
      (∀ x : E3, ‖x‖ < 1 → ∀ v n : E3, ‖v‖ = 1 → ‖n‖ = 1 →
        ContDiffAt ℝ 1 q (x,v,n) ∧ ‖fderiv ℝ q (x,v,n)‖ ≤ R ∧
          R⁻¹ ≤ q (x,v,n) ∧ q (x,v,n) ≤ R ∧ q (x,v,-n) = q (x,v,n)) ∧
      ∀ {S : Set E3} {N e : E3 → E3}, embedded_surface S → ContinuousOn N S →
      (∀ x ∈ S, euclideanUnitNormal S x (N x)) → ∀ x ∈ S, x ≠ 0 → ‖x‖ ≤ 1/2 →
      (‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0) →
      radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x →
        q (x,‖x‖⁻¹ • x,gapBaseNormal S x x) = (√m)⁻¹^2 * exp (θ * radialG F N e x) := by
  obtain ⟨G,A,hA,hg,heq⟩ := radial_last_profile hL hf hell hh
  let B := (L/2)⁻¹ * exp A
  let R : ℝ := max 1 (max (L*exp (-A))⁻¹ (max B (B*A)))
  refine ⟨R,le_max_left _ _,?_⟩
  intro θ m hθ hm hm'
  have hm₀ := (half_pos hL).trans_le hm
  let q := fun p => m⁻¹ * exp (θ * G p)
  refine ⟨q,?_,?_⟩
  · intro x hx v n hv hn
    let p := (x,v,n)
    obtain ⟨hc,ha,hd,he⟩ := hg x hx v n hv hn
    have hb : |θ * G p| ≤ A := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ).trans ha
    have hu : q p ≤ B := mul_le_mul (inv_anti₀ (half_pos hL) hm) (exp_le_exp.mpr (abs_le.mp hb).2)
        (exp_pos _).le (by positivity)
    have hl : L * exp (-A) ≤ q p := mul_le_mul
      ((le_inv_comm₀ hL hm₀).mpr hm') (exp_le_exp.mpr (abs_le.mp hb).1)
        (exp_pos _).le (by positivity)
    have hR : max B (B*A) ≤ R := le_max_of_le_right (le_max_right _ _)
    refine ⟨contDiffAt_const.mul (contDiffAt_const.mul hc).exp,?_,?_,
      hu.trans ((le_max_left _ _).trans hR),?_⟩
    · have hq := ((((hc.differentiableAt one_ne_zero).hasFDerivAt.const_mul θ).exp).const_mul m⁻¹)
      unfold q
      rw [hq.fderiv,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg
        (inv_nonneg.mpr hm₀.le),Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs,← mul_assoc]
      exact (mul_le_mul hu ((mul_le_of_le_one_left (norm_nonneg _) hθ).trans hd)
        (by positivity) (by unfold B; positivity)).trans ((le_max_right _ _).trans hR)
    · have hR' : (L*exp (-A))⁻¹ ≤ R := le_max_of_le_right (le_max_left _ _)
      exact ((inv_le_comm₀ (show 0 < R from zero_lt_one.trans_le (le_max_left _ _))
        (show 0 < L*exp (-A) by positivity)).mpr hR').trans hl
    unfold q
    rw [he]
  intro S N e hs hc hn x hx hx₀ hsmall he hγ
  unfold q
  rw [heq hs hc hn x hx hx₀ hsmall he hγ,inv_pow,sq_sqrt hm₀.le]

end RemovableSingularityLean.StableRemoval

/-!
# Operator, mixed and exceptional terms in the last probability measure

§7. Fix the multiplier bound and the line
tolerance before the bandwidth. Apply the cube estimate to the normalized
density itself. The exceptional-set estimate permits the very same
bounded multiplier, including the reciprocal mass.
-/

namespace RemovableSingularityLean.StableRemoval

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory InnerProductSpace IntrinsicFlux Weights
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "μ" => surfaceMeasure E3
local notation "ν₀" => radialMeasure

private theorem radial_last_cube_measure {S V E : Set E3} {F : E3 → E3 → ℝ}
    {N e : E3 → E3} {W χ h X O B : E3 → ℝ} {m θ ζ κ c : ℝ}
    (hs : MeasurableSet S) (hv : MeasurableSet V) (ha : V ⊆ S)
    (hw : ∀ x ∈ V, 0 < W x)
    (hh : ∀ x ∈ V, h x = (√m)⁻¹^2 * exp (θ * radialG F N e x)) :
    let d := relativeCurvatureRadius S
    let r := fun x => 1/(d x)^2
    let w := V.indicator (fun x => ‖x‖^(-2:ℝ) * χ x^2 * W x)
    let u := fun a : E3 → ℝ => fun x => (w x * h x)*a x
    let I := fun a => ∫ x in S, u a x ∂μ
    let f := radialLastTest F N e W χ θ (√m)⁻¹
    let T := fun x => f x^2*d x^(-2:ℝ)
    let v := fun a : E3 → ℝ => fun x => f x^2*a x
    let J := fun a : E3 → ℝ => ∫ x in V, a x ∂ν₀
    IntegrableOn (u X) S μ → IntegrableOn (u O) S μ →
    IntegrableOn (u B) S μ → IntegrableOn (u r) S μ →
    √(I O) ≤ (1+ζ*c)*√(I X) + c*κ*(1+√(I r)) → I B ≤ (ζ+κ)*I r + κ →
    (∫⁻ x in V ∩ E, ENNReal.ofReal (W x*d x^(-2:ℝ)*χ x^2*h x) ∂ν₀) ≤
      ENNReal.ofReal (κ^2) →
    IntegrableOn (v X) V ν₀ ∧ IntegrableOn (v O) V ν₀ ∧ IntegrableOn (v B) V ν₀ ∧
    IntegrableOn T V ν₀ ∧
    √(J (v O)) ≤ (1+c*ζ)*√(J (v X)) + c*κ*(1+√(J T)) ∧
    J (v B) ≤ (ζ+κ)*J T + κ ∧
    (∫⁻ x in V ∩ E, ENNReal.ofReal (T x) ∂ν₀) ≤ ENNReal.ofReal (κ^2) := by
  intro d r w u I f T v J hx ho hb ht hop hmix hrare
  have heq (x) (hx' : x ∈ V) : f x^2 = χ x^2 * W x * h x := by
    rw [hh x hx']
    simp only [f,radialLastTest,mul_pow,sq_sqrt (hw x hx').le,sq (exp _),← exp_add,add_halves]
    ring
  have hchange (a) (hi : IntegrableOn (u a) S μ) :
      IntegrableOn (v a) V ν₀ ∧ J (v a) = I a := by
    refine band_moment_measure hs hv ha hi (fun x hx' => by simp [u,w,hx'.2]) ?_
    intro x hx'
    unfold v u w
    rw [indicator_of_mem hx',heq x hx']
    ring
  have hr : v r = T := by
    funext x
    unfold v r T
    rw [rpow_neg (show 0 ≤ d x from div_nonneg ENNReal.toReal_nonneg (norm_nonneg x)),rpow_two,
      one_div]
  obtain ⟨hit,het⟩ := hchange r ht
  rw [hr] at hit het
  refine ⟨(hchange X hx).1,(hchange O ho).1,(hchange B hb).1,hit,?_,?_,?_⟩
  · rw [(hchange O ho).2,(hchange X hx).2,het,mul_comm c ζ]
    exact hop
  · rw [(hchange B hb).2,het]
    exact hmix
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hrare
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
    (ae_restrict_mem hv)] with x hx'
  unfold T
  rw [heq x hx']
  congr 1
  ring

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem radial_last_cube_geometry (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S K : Set E3} (hK : IsCompact K) (hsub : K ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ K) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ K)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hsup : Function.support k ⊆ Icc (-1) 1) (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (heven : Function.Even k) {A ϑ η ζ L : ℝ} (hA : 0 ≤ A)
    (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1) (hη : η ∈ Ioo (0:ℝ) 1) (hζ : 0 < ζ) (hL : 0 < L) :
    let F := fun y n => chartIntegrand φ G (y,n)
    let d := relativeCurvatureRadius S
    let ν := fun x => gapBaseNormal S x x
    let P := fun x => joP F (x,ν x)
    (∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀,
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1/6 ∧ ∀ c ∈ Ioc (0:ℝ) c₀,
    ∀ {α K₁ C' H' ε : ℝ}, 0 < α → α ≤ 1 → 0 ≤ K₁ → 1 ≤ C' → 8 ≤ H' →
    c < (1/1000)*η/8 → ∀ {δ : ℕ → ℝ}, (∀ l, 0 < δ l) →
    (∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ min (1/4) ((1/1000+1/20)*ϑ/12)) →
    ∀ {j : ℕ}, (∀ l < j+1, bandExponent α c l ∈ Icc (ϑ/2) 1) →
    ∀ {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → Monotone ψ → (∀ z, z ≤ -1 → ψ z = 0) →
    (∀ z, 0 ≤ z → ψ z = 1) → ∀ κ : ℝ, 0 < κ →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioc (0:ℝ) τ₀, ∀ᶠ M : ℝ in atTop,
    let W := bandIterate S α ε M δ k J c
    let θ := bandExponent α c
    let Φ := fun l => countPhi S (W l) k (θ l) (δ (l+1)*M) J
    let Z := fun l => bandZ S (W l) (θ l)
    let V := countCore S M δ (j+1)
    0 < initialMass S α ε M →
    (∀ l < j+1, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) →
    (∀ l ≤ j+1, (∀ x ∈ countDomain S M δ l, 0 < W l x) ∧
      bandRegular E3 S (countDomain S M δ l) (W l)) →
    (∀ l < j+1, ∀ x ∈ countDomain S M δ l, d x * ‖Z l x‖ ≤ A) →
    (∀ l ≤ j, IntegrableOn (bandMomentDensity S (W l) ψ η M δ l)
        (countInterior S M δ l) radialMeasure ∧
      (∫ x in countInterior S M δ l, bandMomentDensity S (W l) ψ η M δ l x ∂radialMeasure) ≤ K₁) →
    (∀ l < j+1, bandStepCosts S M δ l (initialWeight S α ε M) (W l) k α J c ψ η C' H' τ) →
    ∀ {n e : E3 → E3}, ContinuousOn n S → (∀ x ∈ S, euclideanUnitNormal S x (n x)) →
    (∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪n x,e x⟫ = 0) →
    (∀ x ∈ S, radialSpeed n x • (‖x‖ • tubeCross (n x) (e x)) = tubeCross (n x) x) →
    ∀ χ : E3 → ℝ, ContinuousOn χ V → (∀ x ∈ V, |χ x| ≤ 1) →
    (∀ x ∈ countInterior S M δ (j+1), χ x = 1) →
    let m := ∫ x in S, χ x^2 * W (j+1) x * exp (θ (j+1) * radialG F n e x) ∂ν₀
    let f := radialLastTest F n e (W (j+1)) χ (θ (j+1)) (√m)⁻¹
    let T := fun x => f x^2*d x^(-2:ℝ)
    let Q := fun Y : E3 → E3 => fun x => f x^2*P x (Y x) (Y x)
    let I := fun a : E3 → ℝ => ∫ x in V, a x ∂ν₀
    L/2 ≤ m → m ≤ L⁻¹ →
    ∀ i < j+1, ∀ (H : E3 → E3) (mixed : E3 → ℝ),
    let D := countDomain S M δ (i+1)
    let t := bandLength (δ (i+1)*M)
    let g := scaledKernel k (δ (i+1)*M) J
    let E := bandExceptional S (W i) (θ i) (δ (i+1)*M) J
    let O := Q (fun x => Z i x - c • H x)
    let B := fun x => f x^2 * |mixed x|
    Measurable H → Measurable mixed →
    (∀ x ∈ D, ∀ p u s a, bandFrame S M δ i x p u s a →
      let w := bandMass (W i) x (u x)
      let Z' := fun y => Z i (bandPoint x (u x) y)
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let Y' := fun y => (toDual ℝ E3).symm (P x (Y y))
      H x = svProj (ν x) (interiorAverage s w g (θ i) t Z' 0) ∧
      mixed x = edgeAverage s w g (θ i) t (fun _ _ => Y') Z' 0) →
    IntegrableOn (Q (Z i)) V ν₀ ∧ IntegrableOn O V ν₀ ∧ IntegrableOn B V ν₀ ∧
    IntegrableOn T V ν₀ ∧
    √(I O) ≤ (1+c*ζ)*√(I (Q (Z i))) + c*κ*(1+√(I T)) ∧
    I B ≤ (ζ+κ)*I T + κ ∧
    (∫⁻ x in V ∩ E, ENNReal.ofReal (T x) ∂ν₀) ≤ ENNReal.ofReal (κ^2) := by
  intro F d ν P hell
  have hf (x) (hx : x ∈ ball (0:E3) 1) (n : E3) (hn : n ≠ 0) :
      ContDiffAt ℝ 3 (Function.uncurry F) (x,n) :=
    contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall hx)) hn
  obtain ⟨R,hR,hmult⟩ := radial_last_cube_multiplier hL hf hell (chartIntegrand_smul φ hG)
  obtain ⟨_,_,hgeo⟩ := band_cube_geometry hN hW he hG htarget hK hsub hfin hball
    hs hp hstat hstable hk hsup hk₀ hone heven hA hϑ hϑ'
  obtain ⟨J₀,hJ₀,hline⟩ := hgeo hζ
  refine ⟨J₀,hJ₀,?_⟩
  intro J hJ
  obtain ⟨c₀,hc₀,hc₁,hop⟩ := hline J hJ
  refine ⟨c₀,hc₀,hc₁,?_⟩
  intro c hc α K₁ C' H' ε hα hα' hK₁ hC' hH' hcη δ hd hstep j hθ ψ hψ hmon hl hu κ hκ
  choose a ha hh using fun i : Fin (j+1) => hop c hc (ε := ε) hα hα' hK₁ hR hη hcη hd
    hstep (Nat.le_of_lt_succ i.isLt) hθ hψ hmon hl hu κ hκ
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hg := (Finset.eventually_all Finset.univ).mpr fun i _ => hh i
  refine ⟨min (a z) (1/6),lt_min (ha z) (by norm_num),?_⟩
  intro τ hτ
  have hτ' (i) := (hτ.2.trans (min_le_left _ _)).trans (hz i (Finset.mem_univ _))
  have hτ'' : 3*τ ≤ 1/2 := by linarith only [hτ.2.trans (min_le_right _ _)]
  have hδ (l) (hl' : 1 ≤ l) := (hstep l hl').trans (min_le_left _ _)
  have h := band_neighbors hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  have hrare := band_moment_rare_core (j := j) hs hp h hd hδ ⟨hα,hα'⟩
    ⟨hc.1.le,hc.2.trans hc₁⟩ ⟨hη.1,hη.2.le⟩ hC' hτ'' hA J
    (zero_lt_one.trans_le hR) (sq_pos_of_pos hκ)
  filter_upwards [hg,hrare,eventually_ge_atTop (-2*log (1/2:ℝ))] with M hg' hr hM
  intro W θ Φ Z V hmass hnorm hreg hgrad hmoment hcost n e hcn hn he' hγ χ hχ hχ' hχ₁
    m f T Q I hm hm'
  have hc' : c < 1 := (hc.2.trans hc₁).trans_lt (by norm_num)
  have hθ' : |θ (j+1)| ≤ 1 := by
    unfold θ bandExponent
    rw [abs_of_pos (mul_pos hα (pow_pos (sub_pos.mpr hc') _))]
    exact (mul_le_of_le_one_right hα.le (pow_le_one₀ (sub_pos.mpr hc').le
      (sub_le_self 1 hc.1.le))).trans hα'
  obtain ⟨q,hq,heq⟩ := hmult hθ' hm hm'
  let u := fun x => q (x,‖x‖⁻¹ • x,ν x)
  have hV : V ⊆ S := fun _ hx => hx.1.1
  have hsmall (x) (hx : x ∈ V) : ‖x‖ ≤ 1/2 := by
    obtain ⟨hx₀,h₁,_⟩ := count_band_subset M (j+1) hx.1.2
    unfold logRadius at h₁
    rw [← log_le_log_iff hx₀ (by norm_num : (0:ℝ) < 1/2)]
    linarith only [h₁,hM]
  have hq' (x) (hx : x ∈ V) : u x ≤ R := by
    have hu' : ‖‖x‖⁻¹ • x‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp hx.1.2.1)
    exact (hq x (mem_ball_zero_iff.mp (hp.1 (hV hx)).1) _ _ hu'
      (norm_gapBaseNormal hs (hV hx))).2.2.2.1
  have heq' (x) (hx : x ∈ V) : u x = (√m)⁻¹^2 * exp (θ (j+1) * radialG F n e x) :=
    heq hs hcn hn x (hV hx) (hp.1 (hV hx)).2 (hsmall x hx) (he' x (hV hx)) (hγ x (hV hx))
  intro i hi H mixed D t g E O B hH hmix hval
  obtain ⟨_,hgeo'⟩ := hg' ⟨i,hi⟩ (Finset.mem_univ _) hmass hnorm hreg
    hgrad hmoment hC' hH' hτ.1.le (hτ' ⟨i,hi⟩)
    (hcost j (Nat.lt_succ_self _)) H (fun x => |mixed x|) (fun x => tubeMetric F x (ν x))
    hH (continuous_abs.measurable.comp hmix) (fun _ _ => Or.inl rfl) (by
      intro x hx p u' s a ha'
      have h' := hval x hx p u' s a ha'
      exact ⟨h'.1,congrArg abs h'.2⟩)
  obtain ⟨hx,ho,hb,ht,hop',hmix'⟩ := hgeo' χ hχ hχ' hχ₁ _ (Or.inl rfl) q hq
  have hr' := (hr i hi hψ hmon hl hu (hreg i hi.le).1 (hreg i hi.le).2
    (hgrad i hi) hcost χ hχ' _ (Or.inl rfl)).2 u hq'
  let Y := fun x => Z i x - c • H x
  exact radial_last_cube_measure (E := E) (W := W (j+1)) (χ := χ)
    (X := fun x => P x (Z i x) (Z i x)) (O := fun x => P x (Y x) (Y x))
    (B := fun x => |mixed x|) (measurableSet_gap_surface hs)
    (count_core_measurable hs hp M δ (j+1)) hV
    (fun x hx' => (hreg (j+1) le_rfl).1 _ (count_core_subset S M δ (j+1) hx'))
    heq' hx ho hb ht hop' hmix' hr'

/-- Reserve the line and bandwidth costs from the prescribed terminal
exponent. The cubic budget gives an edge error of order at most θ⁶. It fits the
edge tolerance in the contraction at any admissible stopping count. -/
theorem radial_last_line_margin {α β ϑ K : ℝ} (hϑ : 0 < ϑ) (ha : ϑ < α)
    (hb : α < β) (hK : 0 ≤ K) :
    let r := (ϑ/2)^3/(3*(β/α))
    0 < r ∧ ∃ ζ : ℝ, 0 < ζ ∧ ζ < ϑ^10 ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀, C/J ≤ ζ ∧
        (∀ {κ m : ℝ}, κ ≤ ζ → 0 ≤ m → m ≤ K →
          (C/J)*m + ((ζ+κ)*m + κ) ≤ r^2/4) ∧
        ∀ {j : ℕ} {c : ℝ}, j*c ≤ log (2*α/ϑ) → ϑ/2 ≤ bandExponent α c j →
          α * exp (ζ*(j*c)) ≤ β ∧ r ≤ (bandExponent α c j)^3/(3*(β/α)) := by
  intro r
  have ha₀ := hϑ.trans ha
  have hb₀ := ha₀.trans hb
  have hr : 0 < r := by unfold r; positivity
  let T := log (2*α/ϑ)
  have ht : 0 < T := log_pos ((one_lt_div hϑ).mpr (by linarith only [ha,ha₀]))
  have hq : 0 < log (β/α) := log_pos ((one_lt_div ha₀).mpr hb)
  let ζ := min (ϑ^10/2) (min (log (β/α)/T) (r^2/(16*(K+1))))
  have hz : 0 < ζ := lt_min (by positivity) (lt_min (div_pos hq ht) (by positivity))
  refine ⟨hr,ζ,hz,(min_le_left _ _).trans_lt (half_lt_self (by positivity)),?_⟩
  intro C _hC
  refine ⟨max 1 (C/ζ),le_max_left _ _,?_⟩
  intro J hJ
  have hJ' := zero_lt_one.trans_le ((le_max_left _ _).trans hJ)
  have hcost : C/J ≤ ζ := (div_le_iff₀' hJ').mpr
    ((div_le_iff₀ hz).mp ((le_max_right _ _).trans hJ))
  refine ⟨hcost,?_,?_⟩
  · intro κ m hκ hm hm'
    have h₀ : ζ ≤ r^2/(16*(K+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h₁ := (le_div_iff₀ (by positivity : 0 < 16*(K+1))).mp h₀
    have h₂ := mul_le_mul_of_nonneg_right hcost hm
    have h₃ := mul_le_mul_of_nonneg_right hκ hm
    have h₄ := mul_le_mul_of_nonneg_left hm' hz.le
    linarith only [h₁,h₂,h₃,h₄,hκ,hz,mul_nonneg hz.le hK]
  intro j c hj hstop
  have h₀ : ζ ≤ log (β/α)/T := (min_le_right _ _).trans (min_le_left _ _)
  have he := (mul_le_mul_of_nonneg_left hj hz.le).trans ((le_div_iff₀ ht).mp h₀)
  exact ⟨(le_div_iff₀' ha₀).mp ((le_log_iff_exp_le (div_pos hb₀ ha₀)).mp he),
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (half_pos hϑ).le hstop 3) (by positivity)⟩

end RemovableSingularityLean.StableRemoval
