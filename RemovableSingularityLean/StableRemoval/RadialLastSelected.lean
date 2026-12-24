/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialLastSequence
public import RemovableSingularityLean.Weights.BandMomentSelected
import RemovableSingularityLean.Weights.BandMomentTests
import RemovableSingularityLean.Weights.BandTransition
import RemovableSingularityLean.LocalGeometry.TSTwoSided
import RemovableSingularityLean.LocalGeometry.ChartEllipticity
import RemovableSingularityLean.StableRemoval.FullTurnFrame
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic.NormNum
import RemovableSingularityLean.Weights.BandInitialPsi
import RemovableSingularityLean.Weights.BandSheetBound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# From the annular tests to the contradiction at the last exponent

§7. Fix the terminal moment bound before
the stopping exponent. The annular tests may use a larger provisional
bound after choosing the levels. The initial density, the count
estimates and the tests all use the same sequence of scales.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory InnerProductSpace IntrinsicFlux Weights
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "μ" => radialMeasure

private theorem radial_last_selected_index {θ : ℕ → ℝ} {ϑ : ℝ} {p q : ℕ}
    (hp : ∀ i < p, ϑ < θ i) (hp' : θ p ≤ ϑ)
    (hq : ∀ i < q, ϑ < θ i) (hq' : θ q ≤ ϑ) : p = q :=
  le_antisymm (le_of_not_gt fun h => hq'.not_gt (hp q h))
    (le_of_not_gt fun h => hp'.not_gt (hq p h))

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem radial_last_selected (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S k₀ : Set E3} (hk₀ : IsCompact k₀) (hsub : k₀ ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ k₀) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k₀)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {α : ℝ} (hstart : bandStart S α) (ha : 0 < α) (ha' : α < 1) :
    False := by
  let F := fun y w => chartIntegrand φ G (y,w)
  obtain ⟨n,_,hcn,hn,_⟩ := ts_two_sided hs hp
  obtain ⟨e,v,hme,_,he'',_,hγ',_⟩ := full_turn_frame hs (fun hz => (hp.1 hz).2 rfl) hcn hn
  have he' (x) (hx : x ∈ S) := And.intro (he'' x hx).1 (he'' x hx).2.1
  have hγ (x) (hx : x ∈ S) :
      radialSpeed n x • (‖x‖ • tubeCross (n x) (e x)) = tubeCross (n x) x := by
    rw [(he'' x hx).2.2]
    exact hγ' x hx
  let b : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let k := b.normed volume
  have hk : ContDiff ℝ 1 k := b.contDiff_normed
  have hsup : Function.support k ⊆ Icc (-1) 1 := by
    intro x hx
    rw [show k = b.normed volume from rfl,b.support_normed_eq] at hx
    exact abs_le.mp (le_of_lt (by simpa only [Real.norm_eq_abs] using mem_ball_zero_iff.mp hx))
  have hk' (v) : 0 ≤ k v := b.nonneg_normed v
  have hone : ∫ v, k v = 1 := b.integral_normed
  have heven : Function.Even k := b.normed_neg
  obtain ⟨ψ,hψ,hmon,hl,hu,hder⟩ := band_transition
  obtain ⟨L,hL,hL',_,hchart⟩ :=
    chartScale_ellipticity he hG (isCompact_closedBall _ _) htarget zero_lt_one
  have hell (y) (hy : y ∈ ball (0:E3) 1) (v : E3) (hv : ‖v‖ = 1) :
      (L ≤ F y v ∧ F y v ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y v L⁻¹ ∧
      ∀ w : E3, ⟪v, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) v w w := by
    have H := (hchart 0 1 ⟨zero_le_one,le_rfl⟩ y
      (by rw [one_smul,zero_add]; exact ball_subset_closedBall hy)).2.2 v hv
    simp only [chartScale,one_smul,zero_add] at H
    exact H
  obtain ⟨A₀,hA₀,hY⟩ :=
    band_sheet_bound hN hW he hG htarget hk₀ hsub hfin hball hs hp hstat hstable
  have hh := band_neighbors hN hW he hG htarget hk₀ hsub hfin hball hs hp hstat hstable
  obtain ⟨η₀,C₀,_,_,_,r,hr,_,hinit,hsel⟩ :=
    band_moment_selected hs hp hh hstart ha ha' hA₀.le hY
  obtain ⟨a,ha₀,hβ⟩ := band_moment_tests hN hW he hG htarget hk₀ hsub hfin hball
    hs hp hstat hstable hk hsup hk' hone heven hψ hmon hl hu hder ha ha' hA₀
  obtain ⟨β,ξ,hab,hb,hξ,hgap,hL₁⟩ := hsel a ha₀
  obtain ⟨L₁,hηs⟩ := hβ β ξ hab hb hξ hgap
  obtain ⟨η₁,hη₁,hη₀,hsmall⟩ := hL₁ L₁
  obtain ⟨η,⟨hη,A,C,hC,hϑs⟩,hη'⟩ := (hηs.and_eventually
    (show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo (0:ℝ) η₁ from Ioo_mem_nhdsGT hη₁)).exists
  obtain ⟨K,hK,h₀,h₁,hstop⟩ := (hsmall η hη').2 A C hC
  have hK' := zero_le_one.trans hK
  refine radial_last_sequence hN hW he hG htarget hk₀ hsub hfin hball hs hp hstat hstable
    hcn hn hme he' hγ hk hsup hk' hone heven hψ hmon hl hu hA₀.le ha hab hb hη hL hL'
    hK' hell (hϑs.mono ?_)
  rintro ϑ ⟨hϑ,hJs⟩
  obtain ⟨C₁,hC₁,hcounts⟩ := hstop hϑ.1 hϑ.2
  refine (hJs C₁ hC₁).mono ?_
  rintro J ⟨hJ,hcs⟩
  refine hcs.mono ?_
  rintro c ⟨hc,hcη,hsteps⟩ j hmin hhi
  obtain ⟨p,hp',hmin',hlo,hhi',hlog,_,hlevels⟩ :=
    hcounts hk.continuous hsup hk' hone heven hψ hmon hl hu hJ hc.1 hc.2 hcη
  have heq : p = j+1 := radial_last_selected_index hmin' hhi' hmin hhi
  subst p
  refine (hsteps (j+1) hp' hmin hlo hhi hlog).mono ?_
  rintro ε ⟨hε,d,hd,hd',hδs⟩
  obtain ⟨δ,hδ,hd₀,hsep,hq⟩ := hlevels ε hε d hd hd'
  obtain ⟨K₀,⟨H,hH,hτs⟩,hK₀⟩ := ((hδs δ hδ hd₀ hsep).and_eventually
    (eventually_ge_atTop K)).exists
  refine ⟨δ,hd₀,hsep,K₀,C₁,H,hK'.trans hK₀,hC₁,hH,hτs.mono ?_⟩
  rintro τ ⟨hτ,hτ',htests⟩
  have htop := initial_scale_top.comp hr.tendsto_atTop
  apply htop.frequently
  apply Eventually.frequently
  filter_upwards [hinit ε hε 0 1 zero_lt_one,
    hq (by linarith only [hH] : 2 ≤ H) hτ hτ',htop.eventually htests,
    htop.eventually (eventually_ge_atTop (0:ℝ))] with q hi hc' htest hM
  obtain ⟨hmass,_,_,_,_,hw,hg,hg',_⟩ := hi
  obtain ⟨hall,hZ,hpass⟩ := hc'
  have hm : Measurable (initialWeight S α ε (initialScale (r q))) := by
    have hlog' : Measurable logRadius := measurable_norm.log.neg
    unfold initialWeight initialProfile
    fun_prop
  obtain ⟨hi₀,hb₀⟩ := band_initial_psi hs hp hψ hmon hl hu hη.1 (hη'.2.le.trans hη₀)
    (mul_nonneg (hd₀ 1).le hM) (fun x hx => (hw x hx).1) hm hg hg'
  have htest' := htest hM hmass hall hZ
  obtain ⟨hcost,hbound⟩ := hpass (fun i hi hprev => htest' i hi (by
    intro l hl'
    cases l with
    | zero => exact ⟨hi₀,hb₀.trans (h₀.le.trans hK₀)⟩
    | succ l =>
      obtain ⟨hint,hb'⟩ := hprev (l+1) hl' (Nat.succ_pos _)
      exact ⟨hint,hb'.trans hK₀⟩))
  obtain ⟨hnorm,_,hunit,_⟩ := hall (j+1) le_rfl
  obtain ⟨hint,hb',_⟩ := hbound (j+1) le_rfl (Nat.succ_pos _)
  refine ⟨hmass,hnorm,fun i hi => ⟨(hall i hi).2.2.2.1,(hall i hi).2.2.2.2.1⟩,
    fun i hi => hZ i hi.le,?_,hcost,hunit,hint,hb'.trans h₁.le⟩
  intro l hl'
  cases l with
  | zero => exact ⟨hi₀,hb₀.trans (h₀.le.trans hK₀)⟩
  | succ l =>
    obtain ⟨hi,hb'',_⟩ := hbound (l+1) (Nat.le_succ_of_le hl') (Nat.succ_pos _)
    exact ⟨hi,hb''.trans (h₁.le.trans hK₀)⟩

end RemovableSingularityLean.StableRemoval
