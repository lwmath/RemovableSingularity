/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialGamma
public import RemovableSingularityLean.Weights.InitialMeasure
import RemovableSingularityLean.Weights.BandMomentRay
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact cutoff defect in radial area

§7. Differentiate the exponential and the logarithm
on the support of the cutoff. The relative zero germ off the band
gives the identity there without regularity of the weight.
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


private theorem radial_last_product {S : Set E3} {x : E3} {W χ g : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hx₀ : 0 < ‖x‖)
    (hw : 0 < W x) (hW : DifferentiableWithinAt ℝ W S x)
    (hχ : DifferentiableWithinAt ℝ χ S x) (hg : DifferentiableWithinAt ℝ g S x)
    (θ b : ℝ) :
    let a := fun y => √(W y) * exp (θ * g y / 2)
    let f := fun y => b * χ y * a y
    let Γ := ‖x‖ • gapBaseGradient S (fun z => log (W z)) x +
      θ • (‖x‖ • gapBaseGradient S g x)
    f x • Γ - (2:ℝ) • (‖x‖ • gapBaseGradient S f x) =
      (-2*b*a x) • (‖x‖ • gapBaseGradient S χ x) := by
  intro a f Γ
  obtain ⟨p,hpx,_,hm,he,hdp⟩ := band_retract hs hx hx₀
  let G := fun u => gapBaseGradient S u x
  have hP (u : E3 → ℝ) (hu : DifferentiableWithinAt ℝ u S x) :
      HasFDerivAt (fun z => u (p z)) (innerSL ℝ (G u)) x := by
    have hh := band_pullback_proj hs hdp.differentiableAt hm (f := u)
      (by rwa [hpx]) (by rw [hpx,hdp.fderiv])
    rwa [hpx] at hh
  let l := fun y => log (W y)
  let A := innerSL ℝ (G l) + θ • innerSL ℝ (G g)
  have hd : HasFDerivAt (fun z => a (p z)) (a x • ((1/2:ℝ) • A)) x := by
    have ha (y) (hy : 0 < W y) : exp (1/2 * (l y + θ*g y)) = a y := by
      unfold l a
      rw [show 1/2*(log (W y) + θ*g y) = log (W y)/2 + θ*g y/2 by ring,
        exp_add,exp_half,exp_log hy]
    have h := (((hP l (hW.log hw.ne')).add ((hP g hg).const_mul θ)).const_mul (1/2:ℝ)).exp
    simp only [Pi.add_apply,hpx,ha x hw] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(hP W hW).continuousAt.eventually
      (lt_mem_nhds (show 0 < W (p x) from by rwa [hpx]))] with y hy
    exact (ha _ hy).symm
  have hf := band_raise_surface (f := f) hs hpx hm he hdp (((hP χ hχ).const_mul b).mul hd)
  simp only [hpx,A,map_add,map_smul,band_raise_inner] at hf
  rw [← hf]
  unfold Γ f G l
  module

private theorem radial_last_square {W θ g b r : ℝ} {v : E3} (hw : 0 < W) :
    ‖(-2*b*(√W * exp (θ*g/2))) • (r • v)‖^2 =
      4*b^2 * (W * exp (θ*g) * (r^2 * ‖v‖^2)) := by
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt hw.le]
  rw [sq (exp _),← exp_add,add_halves]
  ring

theorem radial_last_defect {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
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
    {D : Set E3} {W χ : E3 → ℝ}
    (hw : ∀ x ∈ D, 0 < W x) (hreg : bandRegular E3 S D W)
    (hχ : LocallyLipschitzOn S χ)
    (hz : ∀ x ∈ S, x ∉ D → χ =ᶠ[𝓝[S] x] fun _ => 0) (θ b : ℝ) :
    let f := radialLastTest F N e W χ θ b
    let Γ := radialGamma F S N e W θ
    ∀ᵐ x ∂(μ).restrict S, radialDefect S f Γ x =
      4*b^2 * (W x * exp (θ * radialG F N e x) * (‖x‖^2 * ‖gapBaseGradient S χ x‖^2)) := by
  intro f Γ
  have hg := (radial_G_c1 hL hf hell hs hp.1 hc hn he hγ).differentiableOn one_ne_zero
  have hm := measurableSet_gap_surface hs
  rw [radialMeasure,restrict_withDensity hm]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem hm,band_moment_test_diff hs hχ] with x hx hχ'
  have hx₀ := norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2)
  by_cases h : x ∈ D
  · have hΓ := (radial_gamma F e W θ hs hc hn hx hx₀).2
    have hu := radial_last_product hs hx hx₀ (hw x h)
      (band_regular_within hs hx hx₀ hreg h) hχ' (hg x hx) θ b
    change f x • (‖x‖ • gapBaseGradient S (fun z => log (W z)) x +
        θ • (‖x‖ • gapBaseGradient S (radialG F N e) x)) -
      (2:ℝ) • (‖x‖ • gapBaseGradient S f x) = _ at hu
    unfold radialDefect Γ
    rw [hΓ,hu]
    exact radial_last_square (hw x h)
  have hc' := hz x hx h
  have hf' : f =ᶠ[𝓝[S] x] fun _ => 0 := by
    filter_upwards [hc'] with y hy
    simp [f,radialLastTest,hy]
  have hzero (u : E3 → ℝ) (hu : u =ᶠ[𝓝[S] x] fun _ => 0) : gapBaseGradient S u x = 0 := by
    simp [gapBaseGradient,gapTangentialGradient,gradientWithin,hu.fderivWithin_eq_of_mem hx]
  simp [radialDefect,hf'.self_of_nhdsWithin hx,hzero f hf',hzero χ hc']

end RemovableSingularityLean.StableRemoval
