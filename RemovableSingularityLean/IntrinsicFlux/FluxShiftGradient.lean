/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayMoments
import RemovableSingularityLean.OneSidedCurvature.HigherLipApprox
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# A supported representative of the tangential gradient norm

§5. The smooth approximations give a measurable
majorant equal almost everywhere on the surface. Set it to zero outside the closure
of the nonzero set, where the test function is locally zero on the
surface, and control its second moment by the flux energy.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped ENNReal

local notation "μ" => surfaceMeasure E3

theorem flux_shift_gradient_weight {S : Set E3} {f : E3 → ℝ} (hs : embedded_surface S)
    (hl : ∃ L, LipschitzOnWith L f S) (hc : HasCompactSupport (S.domRestrict f)) :
    ∃ w : E3 → ℝ≥0∞, Measurable w ∧
      (∀ᵐ x ∂(μ).restrict S, w x = ENNReal.ofReal ‖gapBaseGradient S f x‖) ∧
      (∀ x ∈ S, ENNReal.ofReal ‖gapBaseGradient S f x‖ ≤ w x) ∧
      (∀ x, w x ≠ 0 → x ∈ closure {y ∈ S | f y ≠ 0}) ∧
      (∫⁻ x in S, w x ^ 2 ∂μ) ≤ ∫⁻ x in S, fluxEnergy S f x ∂μ := by
  have hm := measurableSet_gap_surface hs
  obtain ⟨v,_,_,_,_,hv,_,_,hlim⟩ := higher_lip_approx hs isOpen_univ (subset_univ S) hl hc
  have hg : AEMeasurable (fun x => ‖gapBaseGradient S f x‖) ((μ).restrict S) := by
    refine aemeasurable_of_tendsto_metrizable_ae'
      (f := fun n x => ‖gapBaseGradient S (v n) x‖) ?_ ?_
    · exact fun n => (higher_gradient_continuous hs (hv n).1).norm.aemeasurable hm
    exact hlim.mono fun _ h => h.snd_nhds.norm
  let K := closure {y ∈ S | f y ≠ 0}
  have hk : IsClosed K := isClosed_closure
  classical
  let a := fun x => ENNReal.ofReal ‖gapBaseGradient S f x‖
  let v := hg.ennreal_ofReal.mk _
  have hv : a =ᵐ[(μ).restrict S] v := hg.ennreal_ofReal.ae_eq_mk
  obtain ⟨N,hN,hNm,hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp hv)
  let w := K.indicator (N.piecewise (fun _ => ⊤) v)
  have hz (x) (hx : x ∈ S) (hK : x ∉ K) : w x = a x := by
    have hf : f =ᶠ[𝓝[S] x] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin,
        (hk.isOpen_compl.eventually_mem hK).filter_mono nhdsWithin_le_nhds] with y hy hyK
      by_contra hn
      exact hyK (subset_closure ⟨hy,hn⟩)
    have hz : gapBaseGradient S f x = 0 := by
      simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,hf.fderivWithin_eq_of_mem hx,
        fderivWithin_const_apply,map_zero,inner_zero_right,zero_smul,sub_zero]
    unfold a
    rw [hz,norm_zero,ENNReal.ofReal_zero]
    exact indicator_of_notMem hK _
  have he : ∀ᵐ x ∂(μ).restrict S, w x = ENNReal.ofReal ‖gapBaseGradient S f x‖ := by
    filter_upwards [ae_restrict_mem hm,show ∀ᵐ x ∂(μ).restrict S, x ∉ N from ae_iff.mpr (by simpa using hNz),hv] with x hx hn h
    by_cases hK : x ∈ K
    · exact (indicator_of_mem hK _).trans ((piecewise_eq_of_notMem _ _ _ hn).trans h.symm)
    exact hz x hx hK
  have hw : Measurable w :=
    (measurable_const.piecewise hNm hg.ennreal_ofReal.measurable_mk).indicator hk.measurableSet
  refine ⟨w,hw,he,?_,?_,?_⟩
  · intro x hx
    by_cases hK : x ∈ K
    · unfold w
      rw [indicator_of_mem hK]
      by_cases hn : x ∈ N
      · rw [piecewise_eq_of_mem _ _ _ hn]
        exact le_top
      rw [piecewise_eq_of_notMem _ _ _ hn]
      exact (show a x = v x from of_not_not fun h => hn (hN h)).le
    exact (hz x hx hK).ge
  · intro x hx
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  apply lintegral_mono_ae
  filter_upwards [he] with x hx
  rw [hx,← ENNReal.ofReal_pow (norm_nonneg _),fluxEnergy]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
    (mul_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (sq_nonneg _)))

end RemovableSingularityLean.IntrinsicFlux
