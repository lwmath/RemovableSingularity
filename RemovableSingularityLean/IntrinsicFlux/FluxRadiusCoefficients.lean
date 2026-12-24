/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
public import RemovableSingularityLean.IntrinsicFlux.FluxRadialA
import RemovableSingularityLean.IntrinsicFlux.FluxRatioBounds
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Tactic.NormNum

/-!
# Continuity of the radial coefficients in a local normal chart

§5. Use a single local normal to compute the
transverse coefficient, the logarithmic factor and the Hessian
action. No continuity of the pointwise normal choice is needed.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1/2)

theorem flux_radius_coefficients {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {g : E3 → ℝ} {x : E3} {v : E3 → E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hx' : x ∈ K) (hg : defines_surface_at 2 g S x)
    (hv : ‖v x‖ = 1) (ht : ⟪gapLocalNormal g x,v x⟫ = 0)
    (hp : ContDiffAt ℝ 1 (fun y => ((y,gapLocalNormal g y),
      fluxOrientedFrame (gapLocalNormal g y) (v y))) x) :
    let p := fun y => ((y,gapLocalNormal g y),fluxOrientedFrame (gapLocalNormal g y) (v y))
    ContDiffAt ℝ 1 (fluxFrameRatio F ∘ p) x ∧
      (∀ᶠ y in 𝓝[S] x, fluxIntrinsicRatio F S y (v y) = fluxFrameRatio F (p y)) ∧
      ContinuousWithinAt (fun y => fluxRadialA F S y (v y)) S x ∧
      ∀ {w : E3 → E3}, ContinuousWithinAt w S x →
        ContinuousWithinAt (fun y => fluxIntrinsicTensor F S y (w y)) S x := by
  intro p
  let n := gapLocalNormal g x
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  obtain ⟨ho,he⟩ := flux_oriented_frame hn hv ht
  have hmem : p x ∈ fluxFrames := flux_frames_mem hx' hn ho he
  have hxU : x ∈ U := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hx'
  obtain ⟨_,_,hbnd⟩ := flux_ratio_bounds hl hf hell
  have hB := (hbnd (0:E3) 1 (by norm_num) _ hmem).1
  simp only [one_smul,zero_add] at hB
  have hnear : ∀ᶠ y in 𝓝[S] x, y ∈ S ∧ y ∈ U ∧ defines_surface_at 2 g S y := by
    filter_upwards [self_mem_nhdsWithin,
      (isOpen_ball.eventually_mem hxU).filter_mono nhdsWithin_le_nhds,
      (gap_local_normal_eventually hg).filter_mono nhdsWithin_le_nhds] with y hy hy' hy''
    exact ⟨hy,hy',hy''.2.2.1⟩
  refine ⟨hB.comp x hp,hnear.mono (fun y hy =>
    flux_intrinsic_ratio_eq hs hy.1 hy.2.2 (hh y hy.2.1) _),?_,?_⟩
  · obtain ⟨_,hd,_,hP,_⟩ := flux_frame_variations hl hf hell _ hmem
    have hc : ContinuousAt (fun z => (fluxFrameP F z).det) (p x) := by
      simp only [Matrix.det_fin_two]
      exact ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))
    have hr : ContinuousAt (fun y => (fluxFrameP F (p y)).det / fluxFrameP F (p y) 1 1) x :=
      (hc.div (hP 1 1) hd.ne').comp (f := p) hp.continuousAt
    exact hr.continuousWithinAt.congr_of_eventuallyEq_of_mem
      (hnear.mono fun y hy => flux_radial_a_eq hs hy.1 hy.2.2 (hh y hy.2.1) _) hx
  intro w hw
  have hc := (white_coefficients_smooth (hf x hxU n
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)))).fst.continuousAt
  have hP : ContinuousAt (fun y => joP F (p y).1) x :=
    hc.comp (f := fun y => (p y).1) hp.continuousAt.fst
  have h := (InnerProductSpace.toDual ℝ E3).symm.continuous.continuousAt.comp_continuousWithinAt
    (hP.continuousWithinAt.clm_apply hw)
  exact h.congr_of_eventuallyEq_of_mem
    (hnear.mono fun y hy => flux_intrinsic_tensor_eq hs hy.1 hy.2.2 (hh y hy.2.1) _) hx
end RemovableSingularityLean.IntrinsicFlux
