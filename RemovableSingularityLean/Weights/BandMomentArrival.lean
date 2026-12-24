/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAdjustedRadius
import RemovableSingularityLean.IntrinsicFlux.FluxRatioBounds
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.IntrinsicFlux.FluxTieRepresentative
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The two values of the adjusted radius on a regular interface

§7. Take the diameter of the two test values to avoid
a choice of side in the trace integral. The Lipschitz bound is taken
on the original compact set of frames before the annuli are rescaled.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric IntrinsicFlux OneSidedCurvature LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1/2)

/-- The jump divided by the uncorrected weight and by the density of
jump arclength. The value is only used on regular interfaces. -/
@[expose] noncomputable def bandMomentJump (F : E3 → E3 → ℝ) (S P : Set E3)
    (d k : ℝ) (ψ : ℝ → ℝ) (x : E3) : ℝ :=
  let s := fluxRadius S P d k
  let r := fun v => s x * exp (fluxCoreWeight S P d k x * fluxIntrinsicRatio F S x v)
  let A := fluxIncoming S s x
  Metric.diam ((fun v => ψ (r v)) '' A) / ψ (s x) / Metric.diam A

private theorem band_moment_frame_dist (p n a b : E3) (hn : ‖n‖ = 1) :
    dist ((p,n),fluxOrientedFrame n a) ((p,n),fluxOrientedFrame n b) ≤ dist a b := by
  rw [Prod.dist_eq,dist_self,dist_eq_norm,dist_eq_norm]
  refine max_le (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
  intro i
  fin_cases i
  · exact le_rfl
  change ‖tubeCrossL n a - tubeCrossL n b‖ ≤ ‖a-b‖
  rw [← map_sub,tubeCrossL_apply]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [tubeCross_norm_sq,hn,one_pow,one_mul]
  exact sub_le_self _ (sq_nonneg _)

theorem band_moment_arrival {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ A : ℝ, 0 < A ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let G := fun y : E3 => F (c + τ • y)
      ∀ {S P : Set E3} {d k : ℝ}, embedded_surface S →
      let s := fluxRadius S P d k
      ∀ x ∈ fluxInterface S s, x ∈ K → ¬ fluxVertex S s x →
        ∃ u v : ℝ, |u| ≤ A ∧ |v| ≤ A ∧ |u-v| ≤ A * Metric.diam (fluxIncoming S s x) ∧
          ∀ ψ : ℝ → ℝ, bandMomentJump G S P d k ψ x * Metric.diam (fluxIncoming S s x) =
            |ψ (s x * exp u) - ψ (s x * exp v)| / ψ (s x) := by
  obtain ⟨C,hC,hb⟩ := flux_ratio_bounds hl hf hell
  have hr := hb 0 1 (by norm_num)
  simp only [one_smul,zero_add] at hr
  have hloc : LocallyLipschitzOn fluxFrames (fluxFrameRatio F) := by
    intro p hp
    obtain ⟨L,V,hV,hL⟩ := (hr p hp).1.exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩
  obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact flux_frames_compact
  refine ⟨max C L,hC.trans_le (le_max_left _ _),?_⟩
  intro c τ hc G S P d k hs s x hx hxk hn
  obtain ⟨a,ha,b,hb',hab⟩ := Set.not_subsingleton_iff.mp hx.2
  have he : fluxIncoming S s x = {a,b} := by
    refine Subset.antisymm ?_ (insert_subset ha (singleton_subset_iff.mpr hb'))
    intro z hz
    by_contra h
    exact hn ⟨a,ha,b,hb',z,hz,hab,fun e => h (e ▸ mem_insert _ _),
      fun e => h (e ▸ mem_insert_of_mem _ (mem_singleton _))⟩
  obtain ⟨g,hg⟩ := hs x hx.1
  let n := gapLocalNormal g x
  have hN : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  let z := fun w => ((c + τ • x,n),fluxOrientedFrame n w)
  have hz (w) (hw : w ∈ fluxIncoming S s x) : z w ∈ fluxFrames := by
    obtain ⟨hw',ho⟩ := flux_incoming_frame hs hg hw
    obtain ⟨ho',ht⟩ := flux_oriented_frame hN hw' ho
    exact flux_frames_mem ((flux_scale_patch hc).2.1 hxk) hN ho' ht
  have heq (w) : fluxIntrinsicRatio G S x w = fluxFrameRatio F (z w) :=
    flux_intrinsic_ratio_eq (F := G) hs hx.1 hg (hh _) w
  let t := fluxCoreWeight S P d k x
  have ht : |t| ≤ 1 := by
    have hu := flux_core_weight_bounds S P d k x
    rw [abs_of_nonneg (show 0 ≤ t from hu.1)]
    exact hu.2
  have hu (w) (hw : w ∈ fluxIncoming S s x) :
      |t * fluxIntrinsicRatio G S x w| ≤ max C (L : ℝ) := by
    rw [abs_mul,heq]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans
      ((hr _ (hz w hw)).2.1.trans (le_max_left _ _))
  refine ⟨_,_,hu a ha,hu b hb',?_,?_⟩
  · rw [← mul_sub,abs_mul,heq,heq,he,Metric.diam_pair,← Real.dist_eq]
    exact (mul_le_of_le_one_left dist_nonneg ht).trans
      ((hL.dist_le_mul _ (hz a ha) _ (hz b hb')).trans
        (mul_le_mul (le_max_right C (L : ℝ)) (band_moment_frame_dist _ _ _ _ hN)
          dist_nonneg (hC.le.trans (le_max_left _ _))))
  intro ψ
  unfold bandMomentJump
  change Metric.diam ((fun w => ψ (s x * exp (t * fluxIntrinsicRatio G S x w))) ''
    fluxIncoming S s x) / ψ (s x) / Metric.diam (fluxIncoming S s x) *
    Metric.diam (fluxIncoming S s x) = _
  rw [he,image_pair,Metric.diam_pair,Metric.diam_pair,div_mul_cancel₀ _ (dist_ne_zero.mpr hab),
    Real.dist_eq]

end RemovableSingularityLean.Weights
