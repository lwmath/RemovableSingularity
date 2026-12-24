/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialProjection
public import RemovableSingularityLean.IntrinsicFlux.FluxRatioBounds
import RemovableSingularityLean.LocalGeometry.LogGapNormalEnergySign
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The corrected field on critical levels of the radius

§7. The square of the speed has a
differentiable nonnegative ambient representative. At a zero the
ratio need only be bounded, since the square of the speed already
has zero first derivative.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
open Asymptotics
local notation "D" => fderiv ℝ

theorem radial_direction {n e x : E3} {γ : ℝ} (hn : ‖n‖ = 1) (ht : ⟪n,e⟫ = 0)
    (hγ : γ • (‖x‖ • tubeCross n e) = tubeCross n x) :
    svProj n x = γ • (‖x‖ • e) := by
  have h := congrArg (tubeCrossL n) hγ
  rw [map_smul,map_smul,tubeCrossL_apply,tubeCrossL_apply,tubeCross_cross,tubeCross_cross,
    ht,zero_smul,real_inner_self_eq_norm_sq,hn,one_pow,one_smul,one_smul,zero_sub,
    smul_neg,smul_neg,← neg_sub x _,neg_inj] at h
  exact h.symm

theorem radial_speed_sq {n : E3 → E3} {x : E3} (hx : x ≠ 0) (hn : ‖n x‖ = 1) :
    |⟪x,n x⟫/‖x‖| ≤ 1 ∧ radialSpeed n x ^ 2 = 1 - (⟪x,n x⟫/‖x‖)^2 := by
  have hu : |⟪x,n x⟫/‖x‖| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (norm_nonneg _),div_le_iff₀ (norm_pos_iff.mpr hx),one_mul]
    simpa only [hn,mul_one] using abs_real_inner_le_norm x (n x)
  refine ⟨hu, Real.sq_sqrt (sub_nonneg.mpr ?_)⟩
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) hu

/-- Evaluate an arbitrary representative of a relative differential on a tangent vector. -/
theorem radial_gradient_apply {S : Set E3} {x w : E3} {g φ : E3 → ℝ} {A : E3 →L[ℝ] ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (ht : ⟪gapLocalNormal g x,w⟫ = 0) (hd : HasFDerivWithinAt φ A S x) :
    ⟪gapBaseGradient S φ x,w⟫ = A w := by
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hw : w ∈ tangentConeAt ℝ S x := by
    rw [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp)]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ht
  have hv : ⟪gapBaseNormal S x x,w⟫ = 0 := by
    rcases tube_local_shape hs hx hg with h | h
    · rw [h.1,ht]
    rw [h.1,inner_neg_left,ht,neg_zero]
  rw [gapBaseGradient,NormedSpace.normalize_eq_self_of_norm_eq_one (norm_gapBaseNormal hs hx),
    gapTangentialGradient,inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero,
    inner_gradientWithin_left]
  exact hd.differentiableWithinAt.hasFDerivWithinAt.unique_on hd hw

theorem radial_X_critical {F : E3 → E3 → ℝ} {S : Set E3} {N e : E3 → E3}
    {M : ℝ} (hb : ∀ p ∈ fluxFrames, |fluxFrameRatio F p| ≤ M)
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    {x : E3} (hx : x ∈ S) (hx' : x ≠ 0) (hr : ‖x‖ < 1/8)
    (hγ : radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    (hz : radialSpeed N x = 0) :
    radialX F S N e x = 0 := by
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  let n := gapLocalNormal g
  let d := fun y : E3 => 1 - (⟪y,n y⟫/‖y‖)^2
  have hnx : N x = n x := hN.self_of_nhdsWithin hx
  have h₀ : d x = 0 := by
    unfold d
    rw [← hnx,← (radial_speed_sq hx' (hn x hx).1).2,hz]
    norm_num
  have hmin : IsLocalMin d x := by
    filter_upwards [gap_local_normal_eventually hg,eventually_ne_nhds hx'] with y hy hy'
    rw [h₀]
    exact (sq_nonneg _).trans_eq (radial_speed_sq (n := n) hy' hy.2.1).2
  have hd : DifferentiableAt ℝ d x := by
    have hc' : DifferentiableAt ℝ n x :=
      (gap_local_normal_eventually hg).self_of_nhds.1.differentiableAt one_ne_zero
    have hi : DifferentiableAt ℝ (fun y : E3 => y) x := differentiableAt_id
    simp only [d,div_eq_mul_inv]
    exact (differentiableAt_const (1:ℝ)).sub
      (((hi.inner ℝ hc').mul ((hi.norm ℝ hx').inv (norm_ne_zero_iff.mpr hx'))).pow 2)
  have hsmall := hd.hasFDerivAt.hasFDerivWithinAt (s := S) |>.isLittleO
  simp only [hmin.fderiv_eq_zero,h₀,zero_apply,sub_zero] at hsmall
  have hz' : radialG F N e x = 0 := by simp [radialG,hz]
  have hdz : HasFDerivWithinAt (radialG F N e) (0 : E3 →L[ℝ] ℝ) S x := by
    apply HasFDerivWithinAt.of_isLittleO
    simp only [hz',zero_apply,sub_zero]
    refine IsBigO.trans_isLittleO (IsBigO.of_bound M ?_) hsmall
    have hrx : x ∈ ball (0:E3) (1/2) := mem_ball_zero_iff.mpr (by linarith only [hr])
    filter_upwards [self_mem_nhdsWithin,hN,mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds hrx),mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hx')]
      with y hy hyN hyr hy'
    obtain ⟨ho,hu⟩ := flux_oriented_frame (hn y hy).1 (he y hy).1 (he y hy).2
    have h := hb _ (flux_frames_mem (ball_subset_closedBall hyr) (hn y hy).1 ho hu)
    have hdy : d y = radialSpeed N y ^ 2 := by
      unfold d n
      rw [← hyN,(radial_speed_sq hy' (hn y hy).1).2]
    rw [hdy,Real.norm_of_nonneg (sq_nonneg _),mul_comm M]
    change ‖radialSpeed N y ^ 2 *
      fluxFrameRatio F ((y,N y),fluxOrientedFrame (N y) (e y))‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have ht := radial_X_tangent F e hs hc hn hx
  rw [hnx] at ht
  have hw := radial_gradient_apply hs hx hg ht hdz
  have hR := radial_direction (hn x hx).1 (he x hx).2 hγ
  rw [hz,zero_smul] at hR
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  calc
    _ = ⟪‖x‖ • gapBaseGradient S (radialG F N e) x,radialX F S N e x⟫ := by
      congr 1
      rw [radialX,hR,smul_zero,zero_add]
    _ = 0 := by rw [real_inner_smul_left,hw,zero_apply,mul_zero]

end RemovableSingularityLean.StableRemoval
