/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentWindow
public import RemovableSingularityLean.OneSidedCurvature.HigherPatchStability
import RemovableSingularityLean.Weights.BandRadialProjection
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.IntrinsicFlux.FluxRealWeights
import RemovableSingularityLean.IntrinsicFlux.FluxCoreBranch
import RemovableSingularityLean.IntrinsicFlux.FluxExteriorRays
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusRayData
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability and the total squared costs for the moment tests

§7. Differentiate the first test on
the selected rays and apply scalar stability to it. Its energy
and the three squared remainder terms use the same cutoff cost.
-/

public section

namespace RemovableSingularityLean.Weights

open Real NormedSpace InnerProductSpace IntrinsicFlux OneSidedCurvature LocalGeometry RemovalCriteria
open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology ContDiff ENNReal

local notation "μ" => surfaceMeasure E3
local notation "U₀" => ball (0:E3) 1

private theorem band_moment_f_point {φ : ℝ → ℝ} {η θ : ℝ} {S : Set E3} {x : E3}
    {s χ W : E3 → ℝ} (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ)
    (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    (hη : 0 < η) (hθ : |θ| ≤ 1) (t : ℝ)
    (hs : embedded_surface S) (hx : x ∈ S) (hx₀ : 0 < ‖x‖) (hx₁ : ‖x‖ ≤ 1)
    (hs₀ : 0 < s x) (hds : DifferentiableWithinAt ℝ s S x)
    (hu : ‖gapBaseGradient S s x‖ = 1) (hχ : DifferentiableWithinAt ℝ χ S x)
    (hW : 0 < W x) (hw : DifferentiableWithinAt ℝ W S x) :
    let ψ := bandPsi φ η t
    let f := fun y => χ y * √(W y * ψ (s y))
    let Z := ‖x‖⁻¹ • bandZ S W θ x
    let C := (f x/‖x‖)^2 + (√(W x * ψ (s x)) * ‖gapBaseGradient S χ x‖)^2
    DifferentiableWithinAt ℝ f S x →
    ‖gapBaseGradient S f x‖^2 + f x^2 ≤
      3*C + 2*(f x^2 * ‖Z‖^2) + η^2*(f x/s x)^2 := by
  intro ψ f Z C hf
  let b := bandMomentSlope φ η t (s x)
  obtain ⟨hb,hb'⟩ := band_moment_slope hc hmon hl hr hη t (s x)
  have hb₀ : 0 < b := (half_pos hη).trans_le hb
  obtain ⟨p,hpx,_,hm,_,hdp⟩ := band_retract hs hx hx₀
  let G := fun U => gapBaseGradient S U x
  have hP (U : E3 → ℝ) (hU : DifferentiableWithinAt ℝ U S x) :
      HasFDerivAt (fun z => U (p z)) (innerSL ℝ (G U)) x := by
    have hh := band_pullback_proj hs hdp.differentiableAt hm (f := U)
      (by rwa [hpx]) (by rw [hpx,hdp.fderiv])
    rwa [hpx] at hh
  have hψ : HasDerivAt (fun z => log (ψ z)) (-b/s x) (s x) := by
    have h := band_psi_deriv hc η t (log (s x))
    rw [neg_mul] at h
    rw [div_eq_mul_inv]
    refine (h.comp _ (hasDerivAt_log hs₀.ne')).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs₀] with z hz
    simp only [Function.comp_apply,exp_log hz]
    rfl
  let g := fun y => log (W y)
  let A := innerSL ℝ (G g) + (-b/s x) • innerSL ℝ (G s)
  have hd : HasFDerivAt (fun z => √(W (p z) * ψ (s (p z))))
      (√(W x * ψ (s x)) • ((1/2:ℝ) • A)) x := by
    have ha := hψ.comp_hasFDerivAt_of_eq x (hP s hds) (congrArg s hpx.symm)
    have he (y) (hy : 0 < W y) :
        Real.exp (1/2 * (g y + log (ψ (s y)))) = √(W y * ψ (s y)) := by
      unfold g
      rw [one_div,← div_eq_inv_mul,exp_half,exp_add,exp_log hy,
        exp_log (show 0 < ψ (s y) from exp_pos _)]
    have h := (((hP g (hw.log hW.ne')).add ha).const_mul (1/2:ℝ)).exp
    simp only [Pi.add_apply,Function.comp_apply,hpx,he x hW] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(hP W hw).continuousAt.eventually
      (lt_mem_nhds (show 0 < W (p x) from by rwa [hpx]))] with z hz
    exact (he _ hz).symm
  have hG : innerSL ℝ (G f) =
      (f x/2) • A + √(W x * ψ (s x)) • innerSL ℝ (G χ) := by
    have h := (hP f hf).unique ((hP χ hχ).mul hd)
    rwa [hpx,smul_smul,smul_smul,
      show χ x * √(W x * ψ (s x)) * (1/2) = f x/2 by unfold f;ring] at h
  have hg : ‖G g‖ ≤ ‖Z‖ + ‖x‖⁻¹ := by
    have hR : ‖bandR S x‖ ≤ 1 := by
      rw [band_radial_projection hs hx hx₀]
      exact (tube_proj_le (norm_gapBaseNormal hs hx) _).trans_eq (by
        rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx₀.ne'])
    have hZ : Z = G g - θ • (‖x‖⁻¹ • bandR S x) := by
      unfold Z bandZ
      rw [smul_sub,inv_smul_smul₀ hx₀.ne',smul_comm (‖x‖⁻¹) θ]
    rw [← sub_add_cancel (G g) (θ • (‖x‖⁻¹ • bandR S x)),← hZ]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) hθ).trans
      (mul_le_of_le_one_right (by positivity) hR)
  have hA : ‖A‖^2 ≤ 2*(2*(‖Z‖^2+(‖x‖⁻¹)^2)+(η/s x)^2) := by
    have ha : ‖A‖ ≤ ‖Z‖ + ‖x‖⁻¹ + η/s x := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rwa [innerSL_apply_norm]
      change ‖G s‖ = 1 at hu
      rw [norm_smul,innerSL_apply_norm,hu,mul_one,Real.norm_eq_abs,abs_div,abs_neg,
        abs_of_pos hb₀,abs_of_pos hs₀]
      exact div_le_div_of_nonneg_right hb' hs₀.le
    refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans ((add_sq_le ..).trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add_left (add_sq_le ..) _) (by norm_num)
  have hgf : ‖G f‖^2 ≤ 2*((f x/2)^2*‖A‖^2 +
      (√(W x*ψ (s x))*‖G χ‖)^2) := by
    rw [← innerSL_apply_norm ℝ (G f),hG]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      ((add_sq_le ..).trans_eq ?_)
    rw [norm_smul,norm_smul,innerSL_apply_norm,Real.norm_of_nonneg (sqrt_nonneg _),
      mul_pow ‖f x/2‖,Real.norm_eq_abs,sq_abs]
  have hxf : f x^2 ≤ (f x/‖x‖)^2 := by
    rw [div_pow]
    exact le_div_self (sq_nonneg _) (by positivity) (pow_le_one₀ hx₀.le hx₁)
  unfold C
  change ‖G f‖^2 + f x^2 ≤ 3*((f x/‖x‖)^2 + (√(W x*ψ (s x))*‖G χ‖)^2) + _ + _
  simp only [div_eq_mul_inv] at hA hxf ⊢
  linarith only [hgf,hxf,mul_le_mul_of_nonneg_left hA (sq_nonneg (f x/2)),
    sq_nonneg (√(W x*ψ (s x))*‖G χ‖)]

/-- Bound the first test energy and the remainder from
`band_moment_window` using ordinary area on this very window. -/
theorem band_moment_stability {F : E3 → E3 → ℝ} {l J : ℝ} {S U : Set E3}
    (hl' : 0 < l) (hb : ∀ y ∈ U₀, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U₀, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hi : ∀ y ∈ U₀, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U₀, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hJ : 0 ≤ J) (hjet : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (y,n)‖ ≤ J ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,n)‖ ≤ J)
    (hs : embedded_surface S) (hsub : S ⊆ U) (ho : IsOpen U) (hu : U ⊆ U₀)
    (hstat : stationary F S U) (hstable : stable F S U)
    (hor : ∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧ ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y))
    {φ : ℝ → ℝ} {η θ τ : ℝ} {χ W : E3 → ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (hθ : |θ| ≤ 1) (hτ : |τ| ≤ 1)
    {V K₀ P : Set E3} {H d k : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {T₀ : E3 → ℝ → ℝ}
    (hd : 0 < d) (hk : 0 < k) (hK : K₀ ⊆ ball (0:E3) (1/4))
    (hsel : FluxTurnSelection S V K₀ H d k P A T₀) (hχ : LocallyLipschitzOn S χ)
    (hw : LocallyLipschitzOn S W) (t K D : ℝ) :
    let ψ := bandPsi φ η t
    let s := fluxRadius S P d k
    let f := fun x => χ x * √(W x * ψ (s x))
    let Z := fun x => ‖x‖⁻¹ • bandZ S W θ x
    let C := fun x => (f x/‖x‖)^2 + (√(W x * ψ (s x)) * ‖gapBaseGradient S χ x‖)^2
    let Y := fun x => f x^2 * ‖Z x‖^2
    let Yp := fun x => f x^2 * ⟪fluxIntrinsicTensor F S x (Z x),Z x⟫
    let L := fun x => (K * (2*√(W x * ψ (s x))*‖gapBaseGradient S χ x‖))^2 +
      (K * (|θ*f x| * ‖x‖⁻¹))^2 + (|τ| * |D*f x|)^2
    let Cs := (J^2/l + 3*J)/(l/2)
    LocallyLipschitzOn S f → (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
    (∀ x ∈ closure {x ∈ S | f x ≠ 0}, 0 < W x) →
    IntegrableOn (fluxOrdinaryEnergy S f) S μ → IntegrableOn C S μ →
    IntegrableOn Y S μ → IntegrableOn L S μ → IntegrableOn Yp S μ →
      (∫ x in S, fluxOrdinaryEnergy S f x ∂μ) ≤
        (1+Cs) * (3*(∫ x in S, C x ∂μ) + 2*(∫ x in S, Y x ∂μ) +
          η^2*(∫ x in S, (f x/s x)^2 ∂μ)) ∧
      (∫ x in S, L x ∂μ) ≤ (5*K^2+D^2)*(∫ x in S, C x ∂μ) ∧
      (∫ x in S, Y x ∂μ) ≤ 1/l*(∫ x in S, Yp x ∂μ) := by
  intro ψ s f Z C Y Yp L Cs hf hbuf hW hE hC hY hL hYp
  have hm : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V := fun x hx hn =>
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hbuf x hx hn)
  have hM := (flux_real_weights hs hsel hf hm).2.1
  have hP : surfaceMeasure E3 (insert 0 P) = 0 := by
    let _ := Measure.nullSingletonClass_hausdorff E3 (zero_lt_two : (0 : ℝ) < 2)
    rw [surfaceMeasure,smul_apply,(hsel.1.insert _).countable.measure_zero,smul_zero]
  have hsmall (x) (hx : x ∈ S) : ‖x‖ ≤ 1 := by
    simpa only [dist_zero_right] using (mem_ball.mp (hu (hsub hx))).le
  have hYi : (∫ x in S, Y x ∂μ) ≤ 1/l*(∫ x in S, Yp x ∂μ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hY (hYp.const_mul _) (measurableSet_gap_surface hs) ?_
    intro x hx
    let n := gapBaseNormal S x x
    have hn : ‖n‖ = 1 := norm_gapBaseNormal hs hx
    have hg (g) : ⟪n,gapBaseGradient S g x⟫ = 0 := by
      unfold gapBaseGradient
      rw [normalize_eq_self_of_norm_eq_one hn]
      exact tube_proj_tangent hn _
    have hz : ⟪n,Z x⟫ = 0 := by
      simp only [Z,bandZ,bandR,real_inner_smul_right,inner_sub_right,hg,mul_zero,sub_zero]
    unfold Y Yp
    rw [mul_left_comm (1/l),fluxIntrinsicTensor,fluxTensor,toDual_symm_apply]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc
      _ = 1/l*(l*‖Z x‖^2) := by rw [← mul_assoc,one_div,inv_mul_cancel₀ hl'.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hell x (hu (hsub hx)) n hn _ hz) (by positivity)
  refine ⟨?_,?_,hYi⟩
  swap
  ·
    rw [← integral_const_mul]
    refine integral_mono_ae hL (hC.const_mul _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hP)] with x hx hn
    have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => hn (Or.inl h))
    have hxf : f x^2 ≤ (f x/‖x‖)^2 := by
      rw [div_pow]
      exact le_div_self (sq_nonneg _) (by positivity) (pow_le_one₀ hx₀.le (hsmall x hx))
    have hθ' : (|θ*f x| * ‖x‖⁻¹)^2 ≤ (f x/‖x‖)^2 := by
      rw [mul_pow,sq_abs,mul_pow θ,div_eq_mul_inv,mul_pow (f x) ‖x‖⁻¹]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _)
        (by simpa only [sq_abs] using (pow_le_one₀ (abs_nonneg _) hθ (n := 2)))) (sq_nonneg _)
    have hτ' : (|τ| * |D*f x|)^2 ≤ D^2*(f x/‖x‖)^2 := by
      rw [mul_pow,sq_abs (D*f x),mul_pow]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hτ)).trans
        (mul_le_mul_of_nonneg_left hxf (sq_nonneg _))
    let a := √(W x * ψ (s x)) * ‖gapBaseGradient S χ x‖
    unfold L C
    rw [mul_assoc (2:ℝ),mul_pow K,mul_pow K]
    change K^2*(2*a)^2 + _ + _ ≤ _ * ((f x/‖x‖)^2 + a^2)
    linarith only [hτ',mul_le_mul_of_nonneg_left hθ' (sq_nonneg K),
      mul_nonneg (sq_nonneg K) (sq_nonneg a),mul_nonneg (sq_nonneg D) (sq_nonneg a),
      mul_nonneg (sq_nonneg K) (sq_nonneg (f x/‖x‖))]
  obtain ⟨hlip,hcomp⟩ : (∃ L, LipschitzOnWith L f S) ∧ HasCompactSupport (S.domRestrict f) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hsel
    obtain ⟨_,_,h₀,h₁,_⟩ := ht hf hm
    exact ⟨h₀,h₁⟩
  have hstab := higher_patch_stability hl' hb hh hi hell hJ hjet hs hsub ho hu hstat hstable
    hor f (by rwa [inter_eq_self_of_subset_left hsub]) (by rwa [inter_eq_self_of_subset_left hsub])
  rw [inter_eq_self_of_subset_left hsub] at hstab
  let c := fun x => gapBaseCurvature S x^2 * f x^2
  let u := fun x => ‖gapBaseGradient S f x‖^2 + f x^2
  have hic : IntegrableOn c S μ := by
    have hc' : ContinuousOn c S :=
      ((continuousOn_gapBaseCurvature hs).pow 2).mul (hf.continuousOn.pow 2)
    refine hE.mono' (hc'.aestronglyMeasurable (measurableSet_gap_surface hs)) ?_
    filter_upwards with x
    unfold fluxOrdinaryEnergy c
    rw [Real.norm_of_nonneg (by positivity)]
    linarith only [sq_nonneg ‖gapBaseGradient S f x‖,sq_nonneg (f x)]
  have heq : fluxOrdinaryEnergy S f = fun x => u x + c x := by
    funext x
    unfold fluxOrdinaryEnergy u c
    ring
  have hiu : IntegrableOn u S μ := by
    rw [heq] at hE
    exact (hE.sub' hic).congr (ae_of_all _ fun x => add_sub_cancel_right _ _)
  have hCs : 0 ≤ Cs := by unfold Cs; positivity
  change (∫ x in S, c x ∂μ) ≤ Cs * (∫ x in S, u x ∂μ) at hstab
  rw [heq,integral_add hiu hic]
  refine (add_le_add_right hstab _).trans ?_
  rw [← one_add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hray := ae_imp_of_ae_restrict (flux_exterior_rays hs hd hk hsel)
  have hcy : IntegrableOn (fun x => 3*C x + 2*Y x) S μ :=
    (hC.const_mul 3).add (hY.const_mul 2)
  change IntegrableOn (fun x => (f x / s x)^2) S μ at hM
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hC.const_mul _) (hY.const_mul _),
    ← integral_add hcy (hM.const_mul (η^2))]
  refine integral_mono_ae hiu (hcy.add (hM.const_mul (η^2))) ?_
  filter_upwards [ae_restrict_of_ae hray,ae_restrict_mem (measurableSet_gap_surface hs),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hP),band_moment_test_diff hs hf,
    band_moment_test_diff hs hχ,band_moment_test_diff hs hw] with x h hx hn hf' hχ' hw'
  by_cases hx' : x ∈ closure {x ∈ S | f x ≠ 0}
  · have hm : closedBall x (13/4*d) ⊆ V := by
      obtain ⟨y,⟨hy,hne⟩,hd'⟩ := Metric.mem_closure_iff.mp hx' d hd
      intro z hz
      apply hbuf y hy hne
      rw [mem_closedBall]
      linarith only [mem_closedBall.mp hz,hd',dist_triangle z x y,hd]
    have hx₀ : x ≠ 0 := fun h' => hn (Or.inl h')
    have hxp : x ∉ P := fun h' => hn (Or.inr h')
    have hrep : ∃ p ∈ fluxContributing S P V d k, ∃ θ ∈ Ioc (-π) π,
        ∃ u ∈ Ioo 0 (T₀ p θ), (A p (u,θ)).1 = x := by
      by_cases ho : x ∈ fluxOmega S P d k
      · obtain ⟨p,hp,θ,hθ,u,hu,he⟩ := h ho hm
        have hl₀ := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp.1).1))
          (by norm_num : (0:ℝ) < 20)
        exact ⟨p,hp,θ,hθ,u,⟨hl₀.trans hu.1,hu.2⟩,he⟩
      obtain ⟨p,hp,θ,hθ,u,hu,he,_⟩ := flux_core_branch hs hd hk hsel hx hm ho hxp
      exact ⟨p,hp,θ,hθ,u,hu,he⟩
    obtain ⟨p,hp,α,hα,v,hv,rfl⟩ := hrep
    obtain ⟨_,_,_,hs₀,_,hds,he,hu',_⟩ := flux_radius_ray_data hs hd hk hK hsel hp hα hv
    exact band_moment_f_point hc hmon hl hr hη hθ t hs hx (norm_pos_iff.mpr hx₀)
      (hsmall _ hx) hs₀ hds (he ▸ hu') hχ' (hW _ hx') hw' hf'
  have hz : f =ᶠ[𝓝[S] x] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hx')] with y hy hy'
    exact not_ne_iff.mp fun hne => hy' (subset_closure ⟨hy,hne⟩)
  have hgrad : gapBaseGradient S f x = 0 := by
    simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,hz.fderivWithin_eq_of_mem hx,
      fderivWithin_const_apply,map_zero,inner_zero_right,zero_smul,sub_zero]
  change u x ≤ 3*C x + 2*Y x + η^2*(f x/s x)^2
  unfold u C Y
  rw [hgrad,hz.self_of_nhdsWithin hx,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  positivity

/-- Sum the first test energy and the remainder using the radial
costs. The coefficient H uses only stability and ellipticity.
The tolerance ε for the radial estimate is fixed by ξ and the
coefficient bounds, independently of η and of the partition. -/
theorem band_moment_window_total {η ξ σ l K N d k B a L C D₀ Cc Cz Cs β Q : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (hl : 0 < l) (hK : 0 < K) (hN : 0 ≤ N)
    (hB : 0 ≤ B) (ha : a ≤ svAreaFactor*l/4) (ha' : a ≤ l/8) (hQ : 0 ≤ Q)
    (hξ : 0 < ξ) (hCs : 0 ≤ Cs) (hCc : 0 ≤ Cc) (hCz : 0 ≤ Cz) (hβ : β^2+ξ ≤ 2)
    (F : Finset ℕ) (X P T W₀ W₁ Z₂ M R U V Zp : ℕ → ℝ)
    (hT : ∀ n ∈ F, 0 ≤ T n) (hM : ∀ n ∈ F, 0 ≤ M n) :
    let p := 5*K^2+D₀^2
    let ε := min 1 (ξ^2/(192*p))
    let I := 1/l
    let H := (4+4*I)*(1+Cs)
    let C₀ := (1+Cs)*(3*Cc + 2*I*Cz)
    let C₁ := 12/ξ*(p*Cc)
    let m := ∑ n ∈ F, M n
    let E₀ := Q + η^2*m
    let D := 2*K*N + l/4*(40/(k*d))^2
    let A := η*((K+2)*N + 1 + B) + σ/2
    (∀ n ∈ F,
      (3/4 * X n + (svAreaFactor*l/4)*η*T n ≤ P n + R n +
        η * ((K+2)*N*W₀ n + Z₂ n + K^2*η^2*M n) +
        (B + σ/(2*η))*W₁ n + σ/2 * η^2*M n ∧
      l/8 * η^2*M n ≤ X n + η^2 * D * W₀ n) ∧
      R n ≤ 3*(ξ/48)*η^2*M n + 1/(4*(ξ/48))*U n) →
    (∀ n ∈ F, W₁ n ≤ 2*η*W₀ n + 2*η^3*M n) →
    (∀ n ∈ F, W₀ n ≤ (1+Cs)*(3*V n + 2*Z₂ n + η^2*M n) ∧ U n ≤ p * V n ∧
      Z₂ n ≤ I*Zp n) →
    (∑ n ∈ F, V n) ≤ ε*η^2*m + Cc →
    (∑ n ∈ F, Zp n) ≤ β^2*Q + ξ*E₀ + Cz →
    A*(2*H+2) + (η*K^2 + σ/2) ≤ ξ/8 → A*(2*C₀) + C₁ ≤ C →
    D*(2*H+2) ≤ L → η^2*D*(2*C₀) ≤ C →
      (∑ n ∈ F, W₀ n) ≤ H*E₀ + C₀ ∧
      3/4 * (∑ n ∈ F, X n) + a*η*(∑ n ∈ F, T n) ≤
        (∑ n ∈ F, P n) + ξ/4*(Q + η^2*m) + C ∧
      a*η^2*m ≤ (∑ n ∈ F, X n) + L*η^2*(Q + η^2*m) + C := by
  intro p ε I H C₀ C₁ m E₀ D A hwin hen hstab hV hZ hsmall hC hL hC'
  have hm : 0 ≤ m := Finset.sum_nonneg hM
  have he : 0 ≤ E₀ := by unfold E₀; positivity
  have hp : 0 < p := by unfold p; positivity
  have hI : 0 < I := one_div_pos.mpr hl
  have hH : 0 ≤ H := by unfold H; positivity
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hV' : (∑ n ∈ F, V n) ≤ E₀ + Cc := by
    refine hV.trans (add_le_add_left ?_ _)
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity : 0 ≤ η^2*m) (min_le_left 1 (ξ^2/(192*p)))).trans
      (le_add_of_nonneg_left hQ)
  have hZ' : (∑ n ∈ F, Z₂ n) ≤ I*(2*E₀ + Cz) := by
    refine (Finset.sum_le_sum (s := F) (fun n hn => (hstab n hn).2.2)).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (hZ.trans (add_le_add_left ?_ _)) hI.le
    have h' : Q ≤ E₀ := le_add_of_nonneg_right (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hβ he,
      mul_le_mul_of_nonneg_left h' (sq_nonneg β)]
  have henergy : (∑ n ∈ F, W₀ n) ≤ H*E₀+C₀ := by
    refine (Finset.sum_le_sum (s := F) (fun n hn => (hstab n hn).1)).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
    rw [show H*E₀+C₀ = (1+Cs)*(3*(E₀+Cc)+2*(I*(2*E₀+Cz))+E₀) by unfold H C₀;ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hV' (by norm_num))
      (mul_le_mul_of_nonneg_left hZ' (by norm_num)))
      (le_add_of_nonneg_left hQ)) (by positivity)
  refine ⟨henergy,?_⟩
  refine band_moment_window_sum (H := H) (C₀ := C₀) (C₁ := C₁) (d := d) (k := k)
    hη hσ hl hK hN hB ha ha' hQ hξ hH hC₀ F X P T W₀ W₁ Z₂ M R U hT hM
    hwin hen henergy ?_ ?_ hsmall hC hL hC'
  · rw [mul_add,← mul_assoc] at hZ'
    refine hZ'.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ he) ?_)
    · unfold H
      linarith only [hCs,hI,mul_nonneg hI.le hCs]
    unfold C₀
    exact (show I*Cz ≤ 3*Cc+2*I*Cz by linarith only [hCc,mul_nonneg hI.le hCz]).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hCs))
  refine (Finset.sum_le_sum (s := F) (fun n hn => (hstab n hn).2.1)).trans ?_
  rw [← Finset.mul_sum]
  have hε : p*ε ≤ ξ^2/192 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right 1 (ξ^2/(192*p))) hp.le).trans_eq ?_
    field_simp
  have hid : ξ/12*C₁ = p*Cc := by unfold C₁;field_simp
  refine (mul_le_mul_of_nonneg_left hV hp.le).trans ?_
  rw [hid,mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add_left ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hε (sq_nonneg η)) hm).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hQ) (by positivity))) _

end RemovableSingularityLean.Weights
