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

import RemovableSingularityLean.Weights.BandRadialProjection
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The cutoff and radial derivatives in the discontinuous test

§7. The same transition cost as in the two signed
estimates controls the quadratic term from the derivatives of
the cutoff and the radial power. Its coefficient precedes η.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Filter MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped Topology ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

theorem band_moment_annulus_drift {S : Set E3} {c a f : E3 → ℝ} {θ J : ℝ}
    (hs : embedded_surface S) (hχ : ∃ K, LipschitzOnWith K c S)
    (hk : HasCompactSupport (S.domRestrict c)) (hf : ContinuousOn f S)
    (hx : ∀ x ∈ S, f x ≠ 0 → x ≠ 0)
    (T : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (hJ : 0 ≤ J) (hθ : |θ| ≤ 1) :
    let A := {x ∈ S | f x ≠ 0}
    let H := fun x => (2*a x) • gapBaseGradient S c x +
      (θ*f x) • (‖x‖⁻¹ • bandR S x)
    let L := fun x => if f x = 0 then 0 else T x (H x) (H x)
    let V := fun x => (f x/‖x‖)^2 + (a x * ‖gapBaseGradient S c x‖)^2
    ContinuousOn a A → ContinuousOn T A →
    (∀ x ∈ A, ∀ v, |T x v v| ≤ J * ‖v‖ * ‖v‖) → IntegrableOn V S μ →
      IntegrableOn L S μ ∧ (∫ x in S, L x ∂μ) ≤ 8*J*(∫ x in S, V x ∂μ) := by
  intro A H L V ha hT hbound hi
  let ν := (μ).restrict S
  have hS := measurableSet_gap_surface hs
  have hA : MeasurableSet A := by
    obtain ⟨U,hU,hu⟩ := continuousOn_iff'.mp hf ({0}ᶜ : Set ℝ) isClosed_singleton.isOpen_compl
    change MeasurableSet (S ∩ f ⁻¹' ({0}ᶜ : Set ℝ))
    rw [inter_comm,hu]
    exact hU.measurableSet.inter hS
  have hsub : A ⊆ S := fun _ h => h.1
  let R := fun x : E3 => ‖x‖⁻¹ • bandR S x
  have hr : ContinuousOn R A := by
    have hn (x) (h : x ∈ A) : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (hx x h.1 h.2)
    have hg : ContinuousOn (gapBaseGradient S (fun z => log ‖z‖)) A := by
      intro x h
      refine (flux_branch_gradient_continuous hs h.1
        (Z := fun z => log ‖z‖) ?_ EventuallyEq.rfl).mono hsub
      exact (contDiffAt_id.norm ℝ (hx x h.1 h.2)).log (hn x h)
    exact (continuousOn_id.norm.inv₀ hn).smul (continuousOn_id.norm.smul hg)
  obtain ⟨v,_,_,_,_,hv,_,_,hlim⟩ := higher_lip_approx hs isOpen_univ (subset_univ S) hχ hk
  let Y := fun n x => (2*a x) • gapBaseGradient S (v n) x + (θ*f x) • R x
  have hm : AEMeasurable (fun x => T x (H x) (H x)) (ν.restrict A) := by
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n x => T x (Y n x) (Y n x)) ?_ ?_
    · intro n
      have hy : ContinuousOn (Y n) A :=
        ((continuousOn_const.mul ha).smul ((higher_gradient_continuous hs (hv n).1).mono hsub)).add
          ((continuousOn_const.mul (hf.mono hsub)).smul hr)
      exact ((hT.clm_apply hy).clm_apply hy).aemeasurable hA
    filter_upwards [ae_restrict_of_ae hlim] with x h
    have hy : Tendsto (fun n => Y n x) atTop (𝓝 (H x)) :=
      (tendsto_const_nhds.smul h.snd_nhds).add tendsto_const_nhds
    have ht : Continuous (fun z => T x z z) :=
      ((T x).continuous).clm_apply continuous_id
    exact (ht.tendsto _).comp hy
  have hL : AEMeasurable L ν := by
    refine ((aemeasurable_indicator_iff hA).mpr hm).congr ?_
    filter_upwards [ae_restrict_mem hS] with x h
    by_cases hz : f x = 0
    · simp [A,hz,L]
    rw [indicator_of_mem (show x ∈ A from ⟨h,hz⟩)]
    exact (ite_eq_right hz).symm
  have hp : ∀ᵐ x ∂ν, ‖L x‖ ≤ 8*J*V x := by
    filter_upwards [ae_restrict_mem hS] with x h
    by_cases hz : f x = 0
    · rw [show L x = 0 from ite_eq_left hz,norm_zero]
      unfold V
      positivity
    have hx₀ := norm_pos_iff.mpr (hx x h hz)
    have hR : ‖bandR S x‖ ≤ 1 := by
      rw [band_radial_projection hs h hx₀]
      exact (tube_proj_le (norm_gapBaseNormal hs h) _).trans_eq (by
        rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx₀.ne'])
    have hr' : ‖(θ*f x) • R x‖ ≤ |f x/‖x‖| := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hx₀,div_eq_mul_inv]
      refine mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hθ) ?_
        (norm_nonneg _) (abs_nonneg _)
      unfold R
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hR
    have hH : ‖H x‖^2 ≤ 8 * V x := by
      have hb := (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le
        ((2*a x) • gapBaseGradient S c x) ((θ*f x) • R x)).trans
          (add_le_add_right hr' _)) 2).trans (add_sq_le ..)
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_abs] at hb
      unfold V
      linarith only [hb,sq_nonneg (f x/‖x‖)]
    unfold L
    rw [Real.norm_eq_abs,ite_eq_right hz]
    exact (hbound x ⟨h,hz⟩ _).trans (by
      rw [mul_assoc J,← sq,mul_comm 8 J,mul_assoc]
      exact mul_le_mul_of_nonneg_left hH hJ)
  have he := hi.const_mul (8*J)
  have hL' := he.mono' hL.aestronglyMeasurable hp
  refine ⟨hL',?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hL' he (hp.mono fun _ h => (le_abs_self _).trans h)

end RemovableSingularityLean.Weights
