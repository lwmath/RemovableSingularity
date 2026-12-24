/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialLastCost
public import RemovableSingularityLean.StableRemoval.RadialLastMoment
public import RemovableSingularityLean.Weights.BandStepCosts
public import RemovableSingularityLean.Weights.BandIterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The actual last band and the corrected radial test

§7. At the final count the two transition costs come
from the same normalized iterate and the same cutoff. The square
error may be prescribed as small as needed for the edge equation.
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

theorem radial_last_band {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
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
    {δ : ℕ → ℝ} {M α ε J c K C H τ η ξ : ℝ} {i : ℕ} {k φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : η ∈ Ioc (0:ℝ) 1)
    (hδ : 0 ≤ δ (i+1+1)*M) (hM : 400*((i+1 : ℕ):ℝ)+400 ≤ M)
    (hH : 2 ≤ H) (hτ : 3*τ ≤ 1/2) (hξ : 16384*τ ≤ L^2*ξ) :
    let j := i+1
    let W := bandIterate S α ε M δ k J c
    let θ := bandExponent α c j
    let D := bandMomentDensity S (W j) φ η M δ j
    let I := countInterior S M δ j
    let V := countCore S M δ j
    let Γ := radialGamma F S N e (W j) θ
    bandStepCosts S M δ i (initialWeight S α ε M) (W i) k α J c φ η C H τ →
    (∫ x in V, W j x ∂μ) = 1 → bandRegular E3 S (countDomain S M δ j) (W j) →
    IntegrableOn D I μ → (∫ x in I, D x ∂μ) ≤ K → θ ∈ Ioc (0:ℝ) 1 →
    ∃ χ : E3 → ℝ, LocallyLipschitzOn S χ ∧ (∀ x ∈ S, χ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ I, χ x = 1) ∧ (∀ x ∈ S, x ∉ V → χ =ᶠ[𝓝[S] x] fun _ => 0) ∧
      let m := ∫ x in S, χ x^2 * W j x * exp (θ * radialG F N e x) ∂μ
      let f := radialLastTest F N e (W j) χ θ (√m)⁻¹
      let p := fun x => f x^2 * relativeCurvatureRadius S x^(-(2+η/2))
      L/2 ≤ m ∧ m ≤ L⁻¹ ∧
      (∃ J, LipschitzOnWith J f S) ∧ HasCompactSupport (S.domRestrict f) ∧
      (∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ exp (-M/2)) ∧ (∫ x in S, f x^2 ∂μ) = 1 ∧
      IntegrableOn p S μ ∧ (∫ x in S, p x ∂μ) ≤ 2/L^2 * (K+1) ∧
      (∀ x ∈ S, ⟪N x,Γ x⟫ = 0) ∧
      IntegrableOn (radialDefect S f Γ) S μ ∧ (∫ x in S, radialDefect S f Γ x ∂μ) ≤ ξ := by
  intro j W θ D I V Γ hstep hm hreg hiI hI hθ
  have hθ' : |θ| ≤ 1 := by rw [abs_of_pos hθ.1]; exact hθ.2
  have hM' : 0 < M := lt_of_lt_of_le (by positivity) hM
  let d := relativeCurvatureRadius S
  let E := {x ∈ V | M/4 ≤ |logRadius x-M|}
  let T := {x ∈ V | d x ≤ 2*bandCutoff (δ j*M)}
  obtain ⟨_,_,_,hw,_,hlost,hend,hrim⟩ := hstep
  have hw' (x) (hx : x ∈ countDomain S M δ j) : 0 < W j x := (hw x hx).1
  have hsub := count_core_subset S M δ j
  obtain ⟨hE,hT⟩ := radial_cut_regions (M := M) (j := j) (δ := δ) hs hp
  obtain ⟨hiE,hend'⟩ := hend E hE (fun _ hx => hsub hx.1) (fun _ hx => hx.2)
  obtain ⟨hiT,hrim',hiD,hD⟩ := hrim T hT (fun _ hx => hsub hx.1)
    (fun _ hx => hx.2.trans (mul_le_mul_of_nonneg_right hH (exp_pos _).le))
  change IntegrableOn (fun x => W j x*d x^(-4:ℝ)) E μ at hiE
  change (∫ x in E, W j x*d x^(-4:ℝ) ∂μ) < τ at hend'
  have hiW : IntegrableOn (W j) V μ := by
    by_contra h
    exact one_ne_zero (hm.symm.trans (integral_undef h))
  have he' : (∫ x in E, W j x ∂μ) ≤ τ := by
    refine (setIntegral_mono_on (hiW.mono_set (show E ⊆ V from fun _ h => h.1))
      hiE hE ?_).trans hend'.le
    intro x hx
    have hn' : 0 < ‖x‖ := hx.1.1.2.1
    have hd : 0 < d x := lt_trans (exp_pos _) (hx.1.2.resolve_left (Nat.succ_ne_zero i))
    have hd' : d x ≤ 1 := (div_le_one hn').mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans
        (by linarith only [hn']))
    exact le_mul_of_one_le_right (hw' x (hsub hx.1)).le
      (one_le_rpow_of_pos_of_le_one_of_nonpos hd hd' (by norm_num))
  obtain ⟨χ,hχ,hb,hi,hz,hbound⟩ := radial_cutoff (M := M) (j := j) δ hs hp (Nat.succ_pos i) (by unfold j; linarith only [hM])
  obtain ⟨ha,hml,hmu,hf₂,htransfer⟩ := radial_last_density hL hf hell hs hp hc hn he hγ
    hw' hm (hlost.trans (by linarith only [hτ])) hχ hb hi hz hθ'
  obtain ⟨hpos,hiu,hu⟩ := radial_last_moment hs hp hφ hmon hl hr hη hδ hM hw'
    ha hb hz hiI hI hiE hend'.le hiD hD.le
  obtain ⟨hip,hp'⟩ := htransfer _ hpos hiu
  obtain ⟨hlip,hcomp,hrad⟩ := radial_last_admissible hL hf hell hs hp hc hn he hγ
    hM' hw' hreg hχ hz θ (√(∫ x in S, χ x^2 * W j x * exp (θ * radialG F N e x) ∂μ))⁻¹
  refine ⟨χ,hχ,hb,hi,hz,hml,hmu,hlip,hcomp,hrad,hf₂,hip,hp'.trans
    (mul_le_mul_of_nonneg_left (hu.trans (by linarith only [hτ])) (by positivity)),?_,?_⟩
  · intro x hx
    exact (radial_gamma F e _ θ hs hc hn hx (norm_pos_iff.mpr (hp.1 hx).2)).1
  exact radial_last_cost hL hf hell hs hp hc hn he hγ hM' hw' hreg hm hχ hz
    hθ' hml hξ he' hiT hrim'.le hbound

end RemovableSingularityLean.StableRemoval
