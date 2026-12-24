/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialWedgeDisk
public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.LocalGeometry.SVCover
import RemovableSingularityLean.LocalGeometry.SVGlue
import RemovableSingularityLean.LocalGeometry.SVSmooth
import RemovableSingularityLean.LocalGeometry.SVTransfer
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Ring

/-!
# Weak Stokes formula for covectors on a surface

§7. A partition of unity localizes the alternating
density together with the differential of each test function.
The two chart densities have the same orientation sign.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
open MeasureTheory RemovalCriteria
local notation "D" => fderiv ℝ
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : Plane)
open InnerProductSpace
local notation "μ₀" => surfaceMeasure E3

/-- Exterior derivative of the one-form H dN with the orientation fixed by N. -/
@[expose] noncomputable def radialWedge (S : Set E3) (N e : E3 → E3)
    (H : E3 → Cov) (y : E3) : ℝ :=
  let v := tubeCross (N y) (e y)
  let A := svShape S N y
  let L := fderivWithin ℝ H S y
  L (e y) (A v) - L v (A (e y))

private noncomputable def radialBoundary (S : Set E3) (N e : E3 → E3)
    (H : E3 → Cov) (y : E3) : Cov :=
  let v := tubeCross (N y) (e y)
  let A := svShape S N y
  H y (A v) • innerSL ℝ (e y) - H y (A (e y)) • innerSL ℝ v

private theorem radial_wedge_patch {S : Set E3} {N e : E3 → E3} {H : E3 → Cov}
    (hS : MeasurableSet S) (hH : ContDiffOn ℝ 1 H S)
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (p : SVPatch S N) (w : E3 → ℝ) (hw : ContDiff ℝ 1 w) (ht : tsupport w ⊆ p.O) :
    let R := fun y => w y * radialWedge S N e H y + radialBoundary S N e H y (gradient w y)
    IntegrableOn R S μ₀ ∧ (∫ y in S, R y ∂μ₀) = 0 := by
  intro R
  obtain ⟨ψ,hψ,hk,htψ,hψw⟩ := sv_pull_weight p hw ht
  have hc : ContDiff ℝ 1 ψ := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases h : x ∈ tsupport ψ
    · exact hψ x (ball_subset_closedBall (htψ h))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)
  let H₀ := H ∘ p.X
  let G := N ∘ p.X
  have hH₀ (x) (hx : x ∈ Ω p.r) : ContDiffAt ℝ 1 H₀ x := by
    have hc' : ContDiffOn ℝ 1 p.X (Ω p.r) :=
      fun z hz => ((p.hc z (ball_subset_closedBall hz)).of_le (by decide)).contDiffWithinAt
    exact (hH.comp hc' (fun _ hz => (sv_patch_mem p hz).1)).contDiffAt (isOpen_ball.mem_nhds hx)
  have hG (x) (hx : x ∈ Ω p.r) : ContDiffAt ℝ 1 G x := p.hN x (ball_subset_closedBall hx)
  let W := fun x => ψ x * (D H₀ x (b 0) (D G x (b 1)) - D H₀ x (b 1) (D G x (b 0))) +
    (D ψ x (b 0) * H₀ x (D G x (b 1)) - D ψ x (b 1) * H₀ x (D G x (b 0)))
  obtain ⟨hi,hz⟩ := radial_wedge_disk hH₀ hG hc hk htψ
  have hgc : ContinuousOn G (closedBall 0 p.r) :=
    fun x hx => (p.hN x hx).continuousAt.continuousWithinAt
  obtain ⟨σ,hσ,hori⟩ := tube_orientation p.hc p.hi hgc p.hn (fun x hx i => p.ht x hx (b i))
  have heq (x) (hx : x ∈ Ω p.r) : joArea p.X x * R (p.X x) = σ * W x := by
    have hx' := ball_subset_closedBall hx
    have hy := (sv_patch_mem p hx).1
    let T := D p.X x
    let A := svShape S N (p.X x)
    let L := fderivWithin ℝ H S (p.X x)
    have hT := (p.hc x hx').differentiableAt (by decide)
    have hd := ((hH _ hy).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hL : D H₀ x = L.comp T :=
      (hd.comp_hasFDerivAt x hT.hasFDerivAt
        ((isOpen_ball.eventually_mem hx).mono fun _ hz => (sv_patch_mem p hz).1)).fderiv
    have hg (i) : D G x (b i) = A (T (b i)) := (sv_shape_chart p hx (b i)).symm
    have hlocal : ψ =ᶠ[𝓝 x] w ∘ p.X :=
      (isOpen_ball.eventually_mem hx).mono fun z hz => (hψw z hz).1
    have hψ' : D ψ x = (D w (p.X x)).comp T :=
      hlocal.fderiv_eq.trans (fderiv_comp _ (hw.differentiable one_ne_zero _) hT)
    let J := σ * joArea p.X x
    have hframe (B : E3 →L[ℝ] Cov) := radial_wedge_frame (p.hn x hx')
      (he _ hy).1 (he _ hy).2 (p.ht x hx' (b 0)) (p.ht x hx' (b 1)) (hori x hx') B A
    have h₀ : D H₀ x (b 0) (D G x (b 1)) - D H₀ x (b 1) (D G x (b 0)) =
        J * radialWedge S N e H (p.X x) := by
      rw [hL,hg,hg]
      exact hframe L
    have h₁ : D ψ x (b 0) * H₀ x (D G x (b 1)) - D ψ x (b 1) * H₀ x (D G x (b 0)) =
        J * radialBoundary S N e H (p.X x) (gradient w (p.X x)) := by
      have hh := hframe ((D w (p.X x)).smulRight (H (p.X x)))
      simp only [ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul] at hh
      rw [hψ',hg,hg]
      simp only [ContinuousLinearMap.comp_apply,radialBoundary,sub_apply,smul_apply,
        innerSL_apply_apply,smul_eq_mul]
      rw [real_inner_comm (gradient w _) _,inner_gradient_left,real_inner_comm (gradient w _) _,
        inner_gradient_left]
      unfold H₀
      rw [Function.comp_apply,hh]
      unfold J A
      ring
    unfold W R
    rw [h₀,h₁,(hψw x hx).1]
    unfold J
    rcases hσ with h|h <;> rw [h] <;> ring
  have hi' : IntegrableOn (fun x => σ * W x) (Ω p.r) := hi.const_mul σ
  refine sv_area_zero p hS ?_ (hi'.congr_fun
    (fun x hx => (heq x hx).symm) measurableSet_ball) ?_
  · intro y _ hy
    have h : y ∉ tsupport w := mt (@ht y) hy
    simp [R,image_eq_zero_of_notMem_tsupport h,gradient,fderiv_of_notMem_tsupport ℝ h]
  rw [setIntegral_congr_fun measurableSet_ball heq,integral_const_mul]
  change σ * (∫ x in Ω p.r, W x) = 0
  exact mul_eq_zero_of_right _ hz

theorem radial_wedge_zero {S k : Set E3} {N e : E3 → E3} {H : E3 → Cov}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hH : ContDiffOn ℝ 1 H S) (hk : IsCompact k) (hks : k ⊆ S)
    (hz0 : ∀ y ∈ S, y ∉ k → H y = 0) :
    IntegrableOn (radialWedge S N e H) S μ₀ ∧
      (∫ y in S, radialWedge S N e H y ∂μ₀) = 0 := by
  have hcov : ∀ y ∈ S, ∃ p : SVPatch S N, y ∈ p.O := by
    have h := sv_cover hs isOpen_univ (N := N) (by simpa using hc) (by simpa using hn)
    rw [inter_univ] at h
    exact h
  have hm := measurableSet_gap_surface hs
  refine sv_glue (C := radialBoundary S N e H) hm hcov hk hks ?_
    (radial_wedge_patch hm hH he)
  intro y hy hyk
  have h : H =ᶠ[𝓝[S] y] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds hyk)] with z hz hzk
    exact hz0 z hz hzk
  simp [radialWedge,radialBoundary,h.fderivWithin_eq_of_mem hy,h.self_of_nhdsWithin hy]

end RemovableSingularityLean.StableRemoval
