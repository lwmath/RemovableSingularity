/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialLastDefect
public import RemovableSingularityLean.StableRemoval.RadialLastDensity
public import RemovableSingularityLean.StableRemoval.RadialCutCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of the last radial test

§7. The square defect has no derivative of the angular
factor left. After normalization the end and strip costs gain the
factor 16384 divided by the ellipticity constant squared.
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

theorem radial_last_cost {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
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
    (hM : 0 < M) (hw : ∀ x ∈ countDomain S M δ j, 0 < W x)
    (hreg : bandRegular E3 S (countDomain S M δ j) W)
    (hm : (∫ x in countCore S M δ j, W x ∂μ) = 1)
    (hχ : LocallyLipschitzOn S χ)
    (hz : ∀ x ∈ S, x ∉ countCore S M δ j → χ =ᶠ[𝓝[S] x] fun _ => 0)
    {θ m τ ξ : ℝ} (hθ : |θ| ≤ 1) (hml : L/2 ≤ m)
    (hτ : 16384 * τ ≤ L^2 * ξ) :
    let V := countCore S M δ j
    let d := relativeCurvatureRadius S
    let E := {x ∈ V | M/4 ≤ |logRadius x-M|}
    let T := {x ∈ V | d x ≤ 2*bandCutoff (δ j*M)}
    let G := fun x => ‖x‖^2 * ‖gapBaseGradient S χ x‖^2
    let f := radialLastTest F N e W χ θ (√m)⁻¹
    let Γ := radialGamma F S N e W θ
    (∫ x in E, W x ∂μ) ≤ τ →
    IntegrableOn (fun x => W x * d x^(-2:ℝ)) T μ →
    (∫ x in T, W x * d x^(-2:ℝ) ∂μ) ≤ τ →
    (∀ᵐ x ∂(μ).restrict V, G x ≤
      1024 * (E.indicator (fun _ => 1) x + T.indicator (fun y => d y^(-2:ℝ)) x)) →
    IntegrableOn (radialDefect S f Γ) S μ ∧ (∫ x in S, radialDefect S f Γ x ∂μ) ≤ ξ := by
  intro V d E T G f Γ hend hiT hrim hbound
  let u := fun x => W x * G x
  let v := fun x => u x * exp (θ * radialG F N e x)
  obtain ⟨hu,hiu,hcost⟩ := radial_cut_cost hs hp hM hw hm hχ hz hiT hbound
  obtain ⟨hiv,_,hv⟩ := radial_multiplier_integral hL hf hell hs hp hc hn he hγ hθ hiu hu
  have hpos : 0 < m := (half_pos hL).trans_le hml
  have hdef := radial_last_defect hL hf hell hs hp hc hn he hγ hw hreg hχ
    (fun x hx h => hz x hx (fun h' => h (count_core_subset S M δ j h'))) θ (√m)⁻¹
  have heq : radialDefect S f Γ =ᵐ[(μ).restrict S] fun x => 4*m⁻¹ * v x := by
    filter_upwards [hdef] with x hx
    dsimp only [v,u,G]
    rw [hx,inv_pow,sq_sqrt hpos.le]
    ring
  refine ⟨(hiv.const_mul (4*m⁻¹)).congr heq.symm,?_⟩
  rw [integral_congr_ae heq,integral_const_mul]
  have hv₀ : 0 ≤ ∫ x in S, v x ∂μ :=
    setIntegral_nonneg (measurableSet_gap_surface hs) fun x hx =>
      mul_nonneg (hu x hx) (exp_pos _).le
  have hinv := one_div_le_one_div_of_le (half_pos hL) hml
  rw [one_div,one_div] at hinv
  calc
    _ ≤ 4*(L/2)⁻¹ * (L⁻¹ * (1024*(τ+τ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv (by norm_num))
        (hv.trans (mul_le_mul_of_nonneg_left (hcost.trans
          (mul_le_mul_of_nonneg_left (add_le_add hend hrim) (by norm_num))) (by positivity)))
        hv₀ (by positivity)
    _ = 16384 * τ / L^2 := by field_simp; ring
    _ ≤ ξ := (div_le_iff₀' (by positivity : 0 < L^2)).mpr hτ

end RemovableSingularityLean.StableRemoval
