/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCoreWeight
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
import RemovableSingularityLean.IntrinsicFlux.FluxCoreBranch
import RemovableSingularityLean.IntrinsicFlux.FluxPrefix
import RemovableSingularityLean.IntrinsicFlux.FluxRatioBounds
import RemovableSingularityLean.IntrinsicFlux.FluxFanNormal
import RemovableSingularityLean.IntrinsicFlux.FluxUnitNormal
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The scalar correction on a closed radial segment

§7. The core cutoff on a minimizing segment agrees
with the radial formula, including the terminal tie. The remaining
frame ratio extends smoothly across that endpoint in each fan.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux RemovalCriteria
open scoped ENNReal RealInnerProductSpace

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "U" => ball (0 : E3) 1

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem band_moment_fan_core (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {t θ : ℝ} (ht : t ∈ Ico 0 (2*d)) :
    let l := k * cappedRadius S d p / 20
    let x := (A p (t,θ)).1
    x ∈ S ∩ V → fluxRadius S P d k x = l+t →
      fluxCoreWeight S P d k x = fluxRadiusCut (t/l) := by
  intro l x hx hsx
  have hPS : P ⊆ S := hsel.2.1.trans inter_subset_left
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp.1))) (by norm_num)
  have he : fluxEnvelope S P d k x = E (l+t) := by
    rw [← hsx]
    exact (ENNReal.ofReal_toReal (hsel.2.2.2.2.2.2.1 x hx).1.ne).symm
  have hfan := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,hδ,_,_,_,hA,h0,_⟩ := (hfan p hp).1
  obtain ⟨hD,_,hact⟩ := flux_prefix (θ := θ) hs hPS hp.1 hk hδ hA ht
    (congrArg Prod.fst (h0 θ)) he t (right_mem_Icc.mpr ht.1)
  change intrinsicEDist S p x = E t at hD
  rcases le_or_gt t l with h|h
  · have h' := (flux_core_weight_local hs hd hk hsel hx.1 hp.1
      (hD.trans_le (ENNReal.ofReal_le_ofReal h))).self_of_nhdsWithin hx.1
    rw [h',hD,ENNReal.toReal_ofReal ht.1]
  have hΩ : x ∈ fluxOmega S P d k := by
    refine ⟨hx.1,fun q hq => ?_⟩
    by_cases hqp : q = p
    · rw [hqp,hD]
      exact (ENNReal.ofReal_lt_ofReal_iff (hl.trans h)).mpr h
    by_contra! hq'
    obtain ⟨hc,hu,_⟩ := (flux_core_active hs hd hk hsel hx.1 hq hq').self_of_nhdsWithin hx.1
    exact (hu p hp.1 (Ne.symm hqp)).ne (hc.symm.trans hact)
  rw [(flux_core_weight_exterior hs hd hk hsel hΩ).self_of_nhdsWithin hx.1]
  exact (flux_radius_cut.2.2.2.1 _ ((le_div_iff₀ hl).mpr (by linarith only [h,hl]))).symm

theorem band_moment_fan_ratio {ν : E3 → E3} {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hν : ∀ x ∈ S, ContinuousWithinAt ν S x ∧ ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {q : Q} (hq : q.1 ∈ Ioo 0 (2*d)) :
    ContDiffAt ℝ 1 (fun z => fluxIntrinsicRatio F S (A p z).1 (A p z).2) q := by
  let X := fun z => (A p z).1
  let v := fun z => (A p z).2
  let n := fun z => ν (X z)
  let r := fun z => ((X z,n z),fluxOrientedFrame (n z) (v z))
  have hpos : ‖p‖ < 1 / 4 := mem_ball_zero_iff.mp (hK (hsel.2.1 hp.1).2)
  have hfan := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,δ,hδ,_,_,_,hA,h0,_⟩ := (hfan p hp).1
  have hm (z : Q) (hz : z.1 ∈ Ioo 0 (2*d)) :=
    flux_fan_normal (q := z) hs (fun y hy => hν y hy.1) hδ hd' hpos hA
      (fun θ => congrArg Prod.fst (h0 θ)) hz
  have he : (fun z => fluxIntrinsicRatio F S (A p z).1 (A p z).2) =ᶠ[𝓝 q]
      fluxFrameRatio F ∘ r := by
    filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.eventually_mem hq)] with z hz
    obtain ⟨hx,_⟩ := hm z hz
    obtain ⟨g,hg,hνg⟩ := flux_normal_chart hs hx.1 (hν _ hx.1).1 (hν _ hx.1).2
    have hu : X z ∈ U := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hx.2
    unfold Function.comp r n X v
    rw [hνg.self_of_nhdsWithin hx.1]
    exact flux_intrinsic_ratio_eq hs hx.1 hg (hh _ hu) _
  obtain ⟨hx,hn⟩ := hm q hq
  have hi : q.1 ∈ Ioo (-δ) (2*d) := ⟨(neg_lt_zero.mpr hδ).trans hq.1,hq.2⟩
  obtain ⟨hflow,hc⟩ := hA _ hi q.2
  have hr : ContDiffAt ℝ 1 r q := by
    refine (hc.fst.prodMk hn).prodMk (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact hc.snd
    exact (tubeCrossL.contDiff.contDiffAt.comp q hn).clm_apply hc.snd
  obtain ⟨g,hg,hνg⟩ := flux_normal_chart hs hx.1 (hν _ hx.1).1 (hν _ hx.1).2
  have ht := (flux_unit_normal hs hg hflow
    ((isOpen_Ioo.eventually_mem hi).mono fun t ht => (hA t ht q.2).1.1)).1
  have hmem : r q ∈ fluxFrames := by
    have hunit := (gap_local_normal_eventually hg).self_of_nhds.2.1
    obtain ⟨ho,he'⟩ := flux_oriented_frame hunit hflow.2.1 ht
    unfold r n X v
    rw [hνg.self_of_nhdsWithin hx.1]
    exact flux_frames_mem hx.2 hunit ho he'
  obtain ⟨_,_,hbnd⟩ := flux_ratio_bounds hl hf hell
  have hb := (hbnd (0:E3) 1 (by norm_num) _ hmem).1
  simp only [one_smul,zero_add] at hb
  exact (hb.comp q hr).congr_of_eventuallyEq he

end RemovableSingularityLean.Weights
