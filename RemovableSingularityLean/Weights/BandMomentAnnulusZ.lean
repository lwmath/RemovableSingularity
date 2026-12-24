/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulusGradient
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
import RemovableSingularityLean.Weights.BandRadialProjection
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import Mathlib.Tactic.Linarith

/-!
# Comparing the logarithmic vector fields

§7. The equality uses the germ of the weight
only at a nonzero test value. The radial vector and the tensor are
independent of the choice of normal.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Filter LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped Topology RealInnerProductSpace

theorem band_moment_annulus_z {S : Set E3} {R : ℝ} {y : E3} {W w : E3 → ℝ}
    {I : E3 → E3 → ℝ} (hh : ∀ z (t : ℝ), I (R • y) (t • z) = |t| * I (R • y) z)
    (hs : embedded_surface S) (hR : 0 < R) (θ : ℝ) :
    let V := {z : E3 | R • z ∈ S} ∩ {z | 1/64 < ‖z‖ ∧ ‖z‖ < 1/4}
    let J := fun z : E3 => I ((0:E3) + R • z)
    let x := R • y
    embedded_surface V → y ∈ V → 0 < W x → DifferentiableWithinAt ℝ W S x →
    w =ᶠ[𝓝[V] y] (fun z => W (R • z)) →
      bandZ V w θ y = bandZ S W θ x ∧
      fluxIntrinsicTensor J V y = fluxIntrinsicTensor I S x := by
  intro V J x hv hy hw hd he
  have hy₀ : 0 < ‖y‖ := lt_trans (by norm_num) hy.2.1
  have hx : x ∈ S := hy.1
  have hx' : ‖x‖ = R * ‖y‖ := by unfold x; rw [norm_smul,Real.norm_of_nonneg hR.le]
  have hx₀ : 0 < ‖x‖ := by rw [hx']; exact mul_pos hR hy₀
  have hg : ∀ᶠ z in 𝓝[S] x, R⁻¹ • z ∈ V := by
    have ho : IsOpen {z : E3 | 1/64 < ‖z‖ ∧ ‖z‖ < 1/4} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hc : ContinuousWithinAt (fun z : E3 => R⁻¹ • z) S x :=
      (continuous_id.const_smul R⁻¹).continuousWithinAt
    have hb : R⁻¹ • x = y := inv_smul_smul₀ hR.ne' _
    filter_upwards [self_mem_nhdsWithin,hc.eventually (ho.mem_nhds (by change R⁻¹ • x ∈ _; rw [hb]; exact hy.2))] with z hz hz'
    exact ⟨by change R • R⁻¹ • z ∈ S; rwa [smul_inv_smul₀ hR.ne'],hz'⟩
  obtain ⟨hn,hg'⟩ := band_moment_annulus_gradient hs hv hR hy hy₀ (fun _ h => h.1) hg
  let m := gapBaseNormal V y y
  let n := gapBaseNormal S x x
  have hp : svProj m = svProj n := by
    change m = n ∨ m = -n at hn
    rcases hn with h|h
    · rw [h]
    rw [h]
    apply ContinuousLinearMap.ext
    intro v
    change v - ⟪-n,v⟫ • -n = v - ⟪n,v⟫ • n
    rw [inner_neg_left,neg_smul,smul_neg,neg_neg]
  have hr : bandR V y = bandR S x := by
    rw [band_radial_projection hv hy hy₀,band_radial_projection hs hx hx₀,hx']
    change svProj m _ = svProj n ((R*‖y‖)⁻¹ • R • y)
    rw [hp,mul_inv, mul_comm, mul_smul,inv_smul_smul₀ hR.ne']
  have he' : (fun z => log (w z)) =ᶠ[𝓝[V] y] fun z => log (W (R • z)) :=
    he.mono fun _ h => congrArg log h
  have hgr : gapBaseGradient V (fun z => log (w z)) y =
      R • gapBaseGradient S (fun z => log (W z)) x := by
    refine Eq.trans ?_ (hg' (fun z => log (W z)) (hd.log hw.ne'))
    simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,he'.fderivWithin_eq_of_mem hy]
  constructor
  · rw [bandZ,bandZ,hgr,hr,hx',smul_smul,mul_comm]
  have hj : joP J (y,m) = joP I (x,n) := by
    have hJ : J y = I x := by simp only [J,x,zero_add]
    change fderiv ℝ (fderiv ℝ (J y)) m = _
    rw [hJ]
    change m = n ∨ m = -n at hn
    rcases hn with h|h
    · rw [h]; rfl
    rw [h]
    exact tube_hessian_even hh _
  funext v
  exact congrArg (fun P : E3 →L[ℝ] E3 →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ E3).symm (P v)) hj

end RemovableSingularityLean.Weights
