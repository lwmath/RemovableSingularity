/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialFrozenCovector
import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import RemovableSingularityLean.LocalGeometry.LogGapNormalEnergySign
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The tangential derivative of the angular covector

§7. Only the transverse derivative has a leading
rotation term. At zero speed the entire differential vanishes.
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

theorem radial_covector_direction {S : Set E3} {N e : E3 → E3} {B : Data → Cov} {M : ℝ}
    (hB : ContDiff ℝ ∞ (radialAtOrigin B)) (hM : 0 < M)
    (hb : ∀ p : Data, ((0,p.1.2),p.2) ∈ fluxFrames →
      ‖radialAtOrigin B p‖ ≤ M ∧ ‖D (radialAtOrigin B) p‖ ≤ M)
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hγ : ∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y)
    {x w : E3} (hx : x ∈ S) (hx' : x ≠ 0) (hw : ‖w‖ = 1) (ht : ⟪N x,w⟫ = 0) :
    let E := fluxOrientedFrame (N x) (e x)
    let L := fderivWithin ℝ (radialCovector N e B) S x
    ‖‖x‖ • L w - (radialSpeed N x * ⟪w,E 1⟫) • fluxAngularD B ((0,N x),E)‖ ≤
      4*M*(|⟪x,N x⟫/‖x‖| + ‖x‖*gapBaseCurvature S x + ‖x‖) := by
  intro E L
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  let n := gapLocalNormal g
  let H := radialChartCovector n (radialAtOrigin B)
  have hn' : n x = N x := (hN.self_of_nhdsWithin hx).symm
  have ht' : ⟪n x,w⟫ = 0 := by rw [hn',ht]
  have hγ' : radialSpeed n x = radialSpeed N x := by simp only [radialSpeed,hn']
  have hu : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1 := (gap_local_normal_eventually hg).mono fun _ h => h.2.1
  have hd : ContDiffAt ℝ 1 n x := (gap_local_normal_eventually hg).self_of_nhds.1
  have hD := hd.differentiableAt one_ne_zero
  have hH : DifferentiableAt ℝ H x :=
    (radial_covector_c1 hB hM.le hb hx' hu hd).differentiableAt one_ne_zero
  have heq := radial_covector_eq B hx' hn he hγ hN
  have hw' : w ∈ tangentConeAt ℝ S x := by
    obtain ⟨_,h₁,_,h₂⟩ := (gap_local_normal_eventually hg).self_of_nhds
    rw [gap_tangentConeAt_eq hx hg h₁ (fun z => (h₂ z).mp)]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ht'
  have hL : L w = D H x w := by
    have h := hH.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq heq
      (heq.self_of_nhdsWithin hx)
    exact h.differentiableWithinAt.hasFDerivWithinAt.unique_on h hw'
  rw [hL]
  have hk := gapBaseCurvature_nonneg S x
  have hr := radial_projection_norm (n := n) hx' hu.self_of_nhds
  by_cases hp : svProj (n x) x = 0
  · have hi : ContDiffAt ℝ 1 (fun y : E3 => y) x := contDiffAt_id
    have hsq : ContDiffAt ℝ 1 (radialSpeedSq n) x :=
      contDiffAt_const.sub (((hi.inner ℝ hd).div (hi.norm ℝ hx')
        (norm_ne_zero_iff.mpr hx')).pow 2)
    obtain ⟨hz,_,hz'⟩ := radial_covector_critical hb hx' hu hsq hp
    have hzH : D H x = 0 := hz'.fderiv
    rw [hzH,zero_apply,smul_zero,← hγ',hz,zero_mul,zero_smul,sub_zero,norm_zero]
    positivity
  have hp' : 0 < radialSpeed N x := by
    have h := norm_pos_iff.mpr hp
    rw [hr,hγ'] at h
    exact pos_of_mul_pos_right h (norm_nonneg _)
  have hE : (fun i => radialChart n i x) = E :=
    (radial_chart_local hx' hc hx hn he hγ hp' hN).self_of_nhdsWithin hx
  obtain ⟨ho,hu'⟩ := (radial_connection hu hD hp).2.1.self_of_nhds
  let p := radialChartData n x
  obtain ⟨ha,hb'⟩ := hb p (flux_frames_mem (by simp) hu.self_of_nhds ho hu')
  obtain ⟨_,_,hrem⟩ := radial_covector_rate hB ha hb' hx' hu hD hp hr hw
  have hspin : fluxAngularD (radialAtOrigin B) p = fluxAngularD B ((0,N x),E) := by
    change fluxAngularD B ((0,n x),fun i => radialChart n i x) = _
    rw [hn',hE]
  rw [hspin,hγ',show radialChart n 1 x = E 1 from congrFun hE 1] at hrem
  refine hrem.trans ?_
  have hdn := flux_normal_bound hs hx hg ht' hw
  have hspeed := radial_speed_bound hx' hu.self_of_nhds hD ht' hw
  rw [hn'] at hspeed
  have htilt := (radial_speed_sq (n := N) hx' (hn x hx).1).1
  have hsq : (⟪x,N x⟫/‖x‖)^2 ≤ |⟪x,N x⟫/‖x‖| := by
    rw [← sq_abs]
    exact pow_le_of_le_one (abs_nonneg _) htilt (by decide)
  have h₀ : radialSpeed N x ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have h₁ := mul_le_mul_of_nonneg_left hdn (norm_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ ‖x‖*(1+‖D n x w‖) by positivity)
  rw [mul_comm (4:ℝ) M,mul_assoc M (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hM.le
  linarith only [hspeed,hsq,h₁,h₂,abs_nonneg (⟪x,N x⟫/‖x‖),norm_nonneg x]

end RemovableSingularityLean.StableRemoval
