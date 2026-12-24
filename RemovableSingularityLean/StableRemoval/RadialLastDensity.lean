/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCutMass
public import RemovableSingularityLean.Weights.InitialMeasure
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial correction of the last density

§7. Both the vertical curvature along the angular
direction and the square root of the determinant lie between L
and its reciprocal. The density multiplier obeys the same bounds
for every parameter of absolute value at most one.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
open Real


theorem radial_multiplier {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {N e : E3 → E3} {x : E3} (hx : x ∈ U) (hn : ‖N x‖ = 1)
    (he : ‖e x‖ = 1) (ht : ⟪N x,e x⟫ = 0) {θ : ℝ} (hθ : |θ| ≤ 1) :
    L ≤ exp (θ * radialG F N e x) ∧ exp (θ * radialG F N e x) ≤ L⁻¹ := by
  let P := frameHessian (F x) (N x) (fluxOrientedFrame (N x) (e x))
  let ρ := √P.det
  let d := fluxRotD P 0
  let q := √d / √ρ
  obtain ⟨ho,hu⟩ := flux_oriented_frame hn he ht
  obtain ⟨hp,hb,hρ,hρ',_⟩ := radial_frame_bounds hL hf hell hx hn ho hu
  obtain ⟨hr,hd,hd',_⟩ := flux_phase_derivatives hL hp hb 0
  have hq : L ≤ q := calc
    _ = √L / √(L⁻¹) := by rw [Real.sqrt_inv,div_inv_eq_mul,Real.mul_self_sqrt hL.le]
    _ ≤ _ := div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt hd) (sqrt_pos.mpr hr) (sqrt_le_sqrt hρ')
  have hq' : q ≤ L⁻¹ := calc
    _ ≤ √(L⁻¹) / √L := div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt hd')
      (sqrt_pos.mpr hL) (sqrt_le_sqrt hρ)
    _ = _ := by rw [Real.sqrt_inv,div_eq_mul_inv,← mul_inv,Real.mul_self_sqrt hL.le]
  have hlog : |log q| ≤ -log L := by
    refine abs_le.mpr ⟨?_,?_⟩
    · rw [neg_neg]
      exact log_le_log hL hq
    rw [← log_inv]
    exact log_le_log (hL.trans_le hq) hq'
  have hg : |θ * radialG F N e x| ≤ -log L := by
    change |θ * (radialSpeed N x^2 * log q)| ≤ _
    have h₀ : 0 ≤ radialSpeed N x := Real.sqrt_nonneg _
    have h₁ : radialSpeed N x ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (radialSpeed N x))]
    exact (mul_le_of_le_one_left (by positivity) hθ).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h₀ h₁)).trans hlog)
  constructor
  · exact (log_le_iff_le_exp hL).mp (by simpa only [neg_neg] using (abs_le.mp hg).1)
  rw [← log_le_log_iff (exp_pos _) (inv_pos.mpr hL),log_exp,log_inv]
  exact (abs_le.mp hg).2

theorem radial_multiplier_integral {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    {θ : ℝ} (hθ : |θ| ≤ 1) {u : E3 → ℝ} (hi : IntegrableOn u S μ)
    (hu : ∀ x ∈ S, 0 ≤ u x) :
    let v := fun x => u x * exp (θ * radialG F N e x)
    IntegrableOn v S μ ∧ L * (∫ x in S, u x ∂μ) ≤ (∫ x in S, v x ∂μ) ∧
      (∫ x in S, v x ∂μ) ≤ L⁻¹ * (∫ x in S, u x ∂μ) := by
  intro v
  have hS := measurableSet_gap_surface hs
  have hg := (radial_G_c1 hL hf hell hs hp.1 hc hn he hγ).continuousOn
  have hE : ContinuousOn (fun x => exp (θ * radialG F N e x)) S :=
    continuous_exp.comp_continuousOn (continuousOn_const.mul hg)
  have h (x) (hx : x ∈ S) : L*u x ≤ v x ∧ v x ≤ L⁻¹*u x := by
    obtain ⟨h₁,h₂⟩ := radial_multiplier hL hf hell (hp.1 hx).1 (hn x hx).1
      (he x hx).1 (he x hx).2 hθ
    unfold v
    rw [mul_comm (u x)]
    exact ⟨mul_le_mul_of_nonneg_right h₁ (hu _ hx),mul_le_mul_of_nonneg_right h₂ (hu _ hx)⟩
  have hv : IntegrableOn v S μ := by
    refine (hi.const_mul L⁻¹).mono' (hi.aestronglyMeasurable.mul (hE.aestronglyMeasurable hS)) ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_of_nonneg ((mul_nonneg hL.le (hu x hx)).trans (h x hx).1)]
    exact (h x hx).2
  rw [← integral_const_mul,← integral_const_mul]
  exact ⟨hv,setIntegral_mono_on (hi.const_mul L) hv hS (fun x hx => (h x hx).1),
    setIntegral_mono_on hv (hi.const_mul L⁻¹) hS (fun x hx => (h x hx).2)⟩

theorem radial_last_density {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    {M : ℝ} {j : ℕ} {δ : ℕ → ℝ} {W χ : E3 → ℝ}
    (hw : ∀ x ∈ countDomain S M δ j, 0 < W x)
    (hm : (∫ x in countCore S M δ j, W x ∂μ) = 1)
    (hlost : (∫ x in countCore S M δ j \ (countInterior S M δ j ∩ countBand M (j+1)),
      W x ∂μ) ≤ 1/2)
    (hχ : LocallyLipschitzOn S χ) (hb : ∀ x ∈ S, χ x ∈ Icc (0:ℝ) 1)
    (hi : ∀ x ∈ countInterior S M δ j, χ x = 1)
    (hz : ∀ x ∈ S, x ∉ countCore S M δ j → χ =ᶠ[𝓝[S] x] fun _ => 0)
    {θ : ℝ} (hθ : |θ| ≤ 1) :
    let a := fun x => χ x^2 * W x
    let m := ∫ x in S, a x * exp (θ * radialG F N e x) ∂μ
    let f := radialLastTest F N e W χ θ (√m)⁻¹
    IntegrableOn a S μ ∧ L/2 ≤ m ∧ m ≤ L⁻¹ ∧ (∫ x in S, f x^2 ∂μ) = 1 ∧
    ∀ q : E3 → ℝ, (∀ x ∈ S, 0 ≤ q x) → IntegrableOn (fun x => a x * q x) S μ →
      IntegrableOn (fun x => f x^2 * q x) S μ ∧
      (∫ x in S, f x^2 * q x ∂μ) ≤ 2/L^2 * (∫ x in S, a x * q x ∂μ) := by
  intro a m f
  obtain ⟨hia,ha,ha'⟩ := radial_cut_mass hs hp hw hm hlost hχ hb hi hz
  have hw' (x) (hx : x ∈ S) (hx' : χ x ≠ 0) : 0 < W x := by
    apply hw x
    apply count_core_subset S M δ j
    by_contra h
    exact hx' ((hz x hx h).self_of_nhdsWithin hx)
  have han (x) (hx : x ∈ S) : 0 ≤ a x := by
    by_cases h : χ x = 0
    · simp [a,h]
    exact mul_nonneg (sq_nonneg _) (hw' x hx h).le
  obtain ⟨_,h₁,h₂⟩ := radial_multiplier_integral hL hf hell hs hp hc hn he hγ hθ hia han
  have hml : L/2 ≤ m := (show L/2 = L * (1/2) by ring).le.trans
    ((mul_le_mul_of_nonneg_left ha hL.le).trans h₁)
  have hmu : m ≤ L⁻¹ := h₂.trans (mul_le_of_le_one_right (by positivity) ha')
  have hpos : 0 < m := (half_pos hL).trans_le hml
  have hf₂ : EqOn (fun x => f x^2) (fun x => m⁻¹ * (a x * exp (θ * radialG F N e x))) S := by
    intro x hx
    by_cases h : χ x = 0
    · simp [f,radialLastTest,a,h]
    simp only [f,radialLastTest,a,mul_pow,inv_pow,sq_sqrt hpos.le,sq_sqrt (hw' x hx h).le,
      sq (exp _),← exp_add,add_halves]
    ring
  have hS := measurableSet_gap_surface hs
  refine ⟨hia,hml,hmu,?_,?_⟩
  · rw [setIntegral_congr_fun hS hf₂,integral_const_mul]
    exact inv_mul_cancel₀ hpos.ne'
  intro q hq hiaq
  obtain ⟨hiq,_,huq⟩ := radial_multiplier_integral hL hf hell hs hp hc hn he hγ hθ hiaq
    (fun x hx => mul_nonneg (han x hx) (hq x hx))
  have heq : EqOn (fun x => f x^2 * q x)
      (fun x => m⁻¹ * (a x * q x * exp (θ * radialG F N e x))) S := by
    intro x hx
    dsimp only
    rw [show f x^2 = _ from hf₂ hx]
    ring
  refine ⟨IntegrableOn.congr_fun (hiq.const_mul m⁻¹) heq.symm hS,?_⟩
  rw [setIntegral_congr_fun hS heq,integral_const_mul]
  have hnn : 0 ≤ ∫ x in S, a x * q x ∂μ :=
    setIntegral_nonneg hS fun x hx => mul_nonneg (han x hx) (hq x hx)
  refine (mul_le_mul_of_nonneg_left huq (inv_nonneg.mpr hpos.le)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hnn
  have hinv := one_div_le_one_div_of_le (half_pos hL) hml
  rw [one_div,one_div] at hinv
  exact (mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hL.le)).trans_eq (by field_simp)

end RemovableSingularityLean.StableRemoval
