/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulusMeasurable
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusAE
import RemovableSingularityLean.IntrinsicFlux.FluxBranchSmooth
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.OneSidedCurvature.HigherLipApprox
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-!
# A common measurable set for the corrected volume terms

§7. The adjusted radius only needs to be continuous off
a null set among the points where the test is nonzero. Its logarithm
has the required derivative there by the annulus selection.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3
local notation "Q" => ℝ × ℝ
local notation "U" => ball (0:E3) 1


theorem band_moment_cell_integrable_set {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hK : K ⊆ ball (0:E3) (1/4)) (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (hf : ContinuousOn f S)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    let s := fluxRadius S P d k
    let r := fluxAdjustedRadius F S P d k
    let G := gapBaseGradient S (fun x => log (r x))
    (∀ x ∈ S, f x ≠ 0 → 0 < r x) →
    (∀ᵐ x ∂(μ).restrict S, f x ≠ 0 → DifferentiableWithinAt ℝ (fun y => log (r y)) S x) →
    ∃ B : Set E3, MeasurableSet B ∧ B ⊆ {x ∈ S | f x ≠ 0} ∧
      (∀ᵐ x ∂(μ).restrict S, f x ≠ 0 → x ∈ B) ∧
      (∀ x ∈ B, 0 < s x) ∧ ContinuousOn s B ∧ ContinuousOn r B ∧ ContinuousOn G B := by
  intro s r G hr hdif
  have he := flux_radius_fields_ae hl hh hF hell hs hd hk hK hsel (f := f)
    (fun x hx hn => (closedBall_subset_closedBall (by linarith only [hd])).trans (hbuf x hx hn))
  have h : ∀ᵐ x ∂(μ).restrict S, f x ≠ 0 → 0 < s x ∧ ContinuousWithinAt s S x ∧
      ContinuousWithinAt (fun y => log (r y)) S x ∧ ContinuousWithinAt G S x := by
    filter_upwards [he,hdif] with x hx hx' hn
    exact ⟨(hx hn).1,(hx hn).2.1,(hx' hn).continuousWithinAt,(hx hn).2.2.1⟩
  obtain ⟨N,hN,hm,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let B := (f ⁻¹' ({0}ᶜ : Set ℝ) ∩ S) \ N
  have hS := measurableSet_gap_surface hs
  have hB : MeasurableSet B := by
    obtain ⟨O,hO,ho⟩ := continuousOn_iff'.mp hf ({0}ᶜ : Set ℝ) isClosed_singleton.isOpen_compl
    unfold B
    rw [ho]
    exact (hO.measurableSet.inter hS).diff hm
  have hsub : B ⊆ S := fun _ h => h.1.2
  have ha (x) (hx : x ∈ B) : 0 < s x ∧ ContinuousWithinAt s S x ∧
      ContinuousWithinAt (fun y => log (r y)) S x ∧ ContinuousWithinAt G S x := by
    by_contra hn
    exact hx.2 (hN fun hh' => hn (hh' hx.1.1))
  refine ⟨B,hB,fun _ h => ⟨h.1.2,h.1.1⟩,?_,fun x hx => (ha x hx).1,
    fun x hx => (ha x hx).2.1.mono hsub,?_,fun x hx => (ha x hx).2.2.2.mono hsub⟩
  · have hn : ∀ᵐ x ∂(μ).restrict S, x ∉ N := ae_iff.mpr (by simpa using hnull)
    filter_upwards [ae_restrict_mem hS,hn] with x hx hx' hn'
    exact ⟨⟨hn',hx⟩,hx'⟩
  have hc : ContinuousOn (fun y => log (r y)) B :=
    fun x hx => (ha x hx).2.2.1.mono hsub
  exact (Real.continuous_exp.comp_continuousOn hc).congr (fun x hx => (exp_log (hr x hx.1.2 hx.1.1)).symm)

theorem band_moment_cell_integrable_cut {S B : Set E3} {χ f W s : E3 → ℝ} {φ : ℝ → ℝ}
    (hs : embedded_surface S) (hm : MeasurableSet B) (hsub : B ⊆ S)
    (hx : ∀ x ∈ B, 0 < ‖x‖) (hχ : ∃ K, LipschitzOnWith K χ S)
    (hk : HasCompactSupport (S.domRestrict χ)) (hw : ContinuousOn W B)
    (hf : ContinuousOn f B) (hs' : ContinuousOn s B) (hpos : ∀ x ∈ B, 0 < s x)
    (hc : ContDiff ℝ ∞ φ) (η t θ : ℝ) :
    let H₀ := fun x => (2*√(W x * bandPsi φ η t (s x))) • gapBaseGradient S χ x +
      (θ*f x) • (‖x‖⁻¹ • bandR S x)
    AEMeasurable H₀ ((μ).restrict B) := by
  intro H₀
  have hr : ContinuousOn (fun x => ‖x‖⁻¹ • bandR S x) B := by
    have hn (x) (h : x ∈ B) : ‖x‖ ≠ 0 := (hx x h).ne'
    have hg : ContinuousOn (gapBaseGradient S (fun z => log ‖z‖)) B := by
      intro x h
      refine (flux_branch_gradient_continuous hs (hsub h)
        (Z := fun z => log ‖z‖) ?_ EventuallyEq.rfl).mono hsub
      exact (contDiffAt_id.norm ℝ (norm_ne_zero_iff.mp (hn x h))).log (hn x h)
    exact (continuousOn_id.norm.inv₀ hn).smul (continuousOn_id.norm.smul hg)
  obtain ⟨v,_,_,_,_,hv,_,_,hlim⟩ := higher_lip_approx hs isOpen_univ (subset_univ S) hχ hk
  have hg : AEMeasurable (gapBaseGradient S χ) ((μ).restrict B) := by
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n => gapBaseGradient S (v n)) ?_ ?_
    · exact fun n => ((higher_gradient_continuous hs (hv n).1).mono hsub).aemeasurable hm
    exact (ae_restrict_of_ae_restrict_of_subset hsub hlim).mono fun _ h => h.snd_nhds
  have hψ := (band_psi_smooth hc η t).continuousOn.comp hs' (fun x h => hpos x h)
  exact (((continuousOn_const.mul (hw.mul hψ).sqrt).aemeasurable hm).smul hg).add
    (((continuousOn_const.mul hf).smul hr).aemeasurable hm)

end RemovableSingularityLean.Weights
