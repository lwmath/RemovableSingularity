/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentWindow
import RemovableSingularityLean.IntrinsicFlux.FluxBranchSmooth
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import RemovableSingularityLean.OneSidedCurvature.HigherLipApprox
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Measurability in the signed annular estimate

§7. Discard the common null set for
the incoming rays only on the active set. Measurability of the
cutoff gradient follows from the same approximation used for
ordinary energy.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Filter MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped Topology ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

theorem band_moment_annulus_measurable {S : Set E3} {F : E3 → E3 → ℝ}
    {s c W f : E3 → ℝ} {Z G : E3 → E3} {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hs : embedded_surface S) (hχ : ∃ K, LipschitzOnWith K c S)
    (hk : HasCompactSupport (S.domRestrict c)) (hw : ContinuousOn W S)
    (hf : ContinuousOn f S) (hZ : ContinuousOn Z {x ∈ S | f x ≠ 0})
    (hx : ∀ x ∈ S, f x ≠ 0 → x ≠ 0) (θ η t : ℝ) :
    let e := fluxDirection S s
    let a := fun x => fluxRadialA F S x (e x)
    let b := fun x => bandMomentSlope φ η t (s x)
    let Q := fun x => c x^2 * W x
    let r := fun x => 2*c x*W x*⟪gapBaseGradient S c x,e x⟫ +
      θ*Q x*⟪‖x‖⁻¹ • bandR S x,e x⟫
    let H := fun x => fluxIntrinsicTensor F S x (G x)
    let p := fun x => (a x / s x) • e x
    let C := fun x => if f x = 0 then 0 else
      r x * bandPsi φ η t (s x) * b x * a x / s x
    (∀ᵐ x ∂(μ).restrict S, f x ≠ 0 → 0 < s x ∧ ContinuousWithinAt s S x ∧
      ContinuousWithinAt G S x ∧ ContinuousWithinAt H S x ∧ ContinuousWithinAt p S x) →
    AEMeasurable C ((μ).restrict S) ∧
      AEMeasurable (fun x => f x^2 * ⟪b x • H x,b x • G x⟫) ((μ).restrict S) ∧
      AEMeasurable (fun x => f x^2 * ⟪b x • H x,Z x⟫) ((μ).restrict S) := by
  intro e a b Q r H p C h
  let ν := (μ).restrict S
  have hS := measurableSet_gap_surface hs
  obtain ⟨N,hN,hm,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let A := (f ⁻¹' ({0}ᶜ : Set ℝ) ∩ S) \ N
  have hA : MeasurableSet A := by
    obtain ⟨U,hU,hu⟩ := continuousOn_iff'.mp hf ({0}ᶜ : Set ℝ) isClosed_singleton.isOpen_compl
    unfold A
    rw [hu]
    exact (hU.measurableSet.inter hS).diff hm
  have hsub : A ⊆ S := fun _ h => h.1.2
  have ha (x) (hx : x ∈ A) : 0 < s x ∧ ContinuousWithinAt s S x ∧
      ContinuousWithinAt G S x ∧ ContinuousWithinAt H S x ∧ ContinuousWithinAt p S x := by
    by_contra hn
    exact hx.2 (hN fun hh => hn (hh hx.1.1))
  have hmeas (u : E3 → ℝ) (hu : AEMeasurable u (ν.restrict A))
      (hz : ∀ x, f x = 0 → u x = 0) : AEMeasurable u ν := by
    refine ((aemeasurable_indicator_iff hA).mpr hu).congr ?_
    have hn : ∀ᵐ x ∂ν, x ∉ N := ae_iff.mpr (by simpa using hnull)
    filter_upwards [ae_restrict_mem hS,hn] with x hx hx'
    by_cases h : f x = 0
    · simp [A,h,hz x h]
    exact indicator_of_mem (show x ∈ A from ⟨⟨h,hx⟩,hx'⟩) u
  have hs' : ContinuousOn s A := fun x hx => (ha x hx).2.1.mono hsub
  have hb : ContinuousOn b A :=
    continuousOn_const.mul (continuousOn_const.add (hc.continuous.comp_continuousOn
      (continuousOn_const.mul ((hs'.log (fun _ h => (ha _ h).1.ne')).sub continuousOn_const))))
  have hH : ContinuousOn H A := fun x hx => (ha x hx).2.2.2.1.mono hsub
  have hG : ContinuousOn G A := fun x hx => (ha x hx).2.2.1.mono hsub
  have hp : ContinuousOn p A := fun x hx => (ha x hx).2.2.2.2.mono hsub
  have hZ' := hZ.mono (show A ⊆ {x ∈ S | f x ≠ 0} from fun _ h => ⟨h.1.2,h.1.1⟩)
  have hf' := hf.mono hsub
  refine ⟨hmeas C ?_ (fun _ h => ite_eq_left h),
    hmeas _ (((hf'.pow 2).mul ((hb.smul hH).inner (𝕜 := ℝ) (hb.smul hG))).aemeasurable hA)
      (by intro x h; simp [h]),
    hmeas _ (((hf'.pow 2).mul ((hb.smul hH).inner (𝕜 := ℝ) hZ')).aemeasurable hA)
      (by intro x h; simp [h])⟩
  have hc' := hχ.choose_spec.continuousOn.mono hsub
  have hw' := hw.mono hsub
  have hψ := (band_psi_smooth hc η t).continuousOn.comp hs' (fun x h => (ha x h).1)
  have hr : ContinuousOn (fun x => ‖x‖⁻¹ • bandR S x) A := by
    have hn (x) (h : x ∈ A) : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (hx x h.1.2 h.1.1)
    have hg : ContinuousOn (gapBaseGradient S (fun z => log ‖z‖)) A := by
      intro x h
      refine (flux_branch_gradient_continuous hs h.1.2
        (Z := fun z => log ‖z‖) ?_ EventuallyEq.rfl).mono hsub
      exact (contDiffAt_id.norm ℝ (hx x h.1.2 h.1.1)).log (hn x h)
    exact (continuousOn_id.norm.inv₀ hn).smul (continuousOn_id.norm.smul hg)
  obtain ⟨v,_,_,_,_,hv,_,_,hlim⟩ := higher_lip_approx hs isOpen_univ (subset_univ S) hχ hk
  let g := gapBaseGradient S c
  have hg : AEMeasurable g (ν.restrict A) := by
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n => gapBaseGradient S (v n)) ?_ ?_
    · exact fun n => ((higher_gradient_continuous hs (hv n).1).mono hsub).aemeasurable hA
    exact (ae_restrict_of_ae hlim).mono fun _ h => h.snd_nhds
  let v₀ := fun x => 2*c x*W x*⟪g x,p x⟫ + θ*Q x*⟪‖x‖⁻¹ • bandR S x,p x⟫
  have hv₀ : AEMeasurable v₀ (ν.restrict A) :=
    ((((continuousOn_const.mul hc').mul hw').aemeasurable hA).mul
      (hg.inner (𝕜 := ℝ) (hp.aemeasurable hA))).add
      (((continuousOn_const.mul ((hc'.pow 2).mul hw')).mul
        (hr.inner (𝕜 := ℝ) hp)).aemeasurable hA)
  refine ((hv₀.mul (hψ.aemeasurable hA)).mul (hb.aemeasurable hA)).congr ?_
  filter_upwards [ae_restrict_mem hA] with x hx
  have hne : f x ≠ 0 := hx.1.1
  simp only [Pi.mul_apply,C,ite_eq_right hne,r,v₀,g,p,real_inner_smul_right,Function.comp_apply]
  ring

end RemovableSingularityLean.Weights
