/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayMoments
import RemovableSingularityLean.OneSidedCurvature.HigherLipApprox
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-!
# Finite energy for compactly supported Lipschitz tests

§5. The smooth approximations give a measurable, essentially
bounded tangential gradient. The curvature term is continuous on the
surface. Both terms vanish off the relative support, which has finite area.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped ENNReal

local notation "μ" => surfaceMeasure E3

theorem flux_energy_finite {S : Set E3} {f : E3 → ℝ} (hs : embedded_surface S)
    (hl : ∃ L, LipschitzOnWith L f S) (hc : HasCompactSupport (S.domRestrict f)) :
    AEMeasurable (fluxEnergy S f) ((μ).restrict S) ∧ (∫⁻ y in S, fluxEnergy S f y ∂μ) < ⊤ := by
  have hm := measurableSet_gap_surface hs
  obtain ⟨v,_,B,_,_,hv,_,hb,hlim⟩ := higher_lip_approx hs isOpen_univ (subset_univ S) hl hc
  have hg : AEMeasurable (fun x => ‖gapBaseGradient S f x‖) ((μ).restrict S) := by
    refine aemeasurable_of_tendsto_metrizable_ae'
      (f := fun n x => ‖gapBaseGradient S (v n) x‖) ?_ ?_
    · exact fun n => (higher_gradient_continuous hs (hv n).1).norm.aemeasurable hm
    exact hlim.mono fun _ h => h.snd_nhds.norm
  let w := fun x => (1 + gapBaseCurvature S x ^ 2) * f x ^ 2
  have hw : ContinuousOn w S :=
    (continuousOn_const.add ((continuousOn_gapBaseCurvature hs).pow 2)).mul
      (hl.choose_spec.continuousOn.pow 2)
  refine ⟨((hg.pow_const 2).add (hw.aemeasurable hm)).ennreal_ofReal,?_⟩
  let K := Subtype.val '' tsupport (S.domRestrict f)
  have hk : IsCompact K := hc.isCompact.image continuous_subtype_val
  have hks : K ⊆ S := Subtype.coe_image_subset _ _
  have harea : μ K < ⊤ := by
    refine finite_area_of_compact_c1 ?_ hk hks
    intro x hx
    obtain ⟨g,hg⟩ := hs x hx
    exact ⟨g,hg.1.of_le (by norm_num),hg.2⟩
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hw.mono hks)
  have hdom : fluxEnergy S f ≤ᵐ[(μ).restrict S]
      K.indicator (fun _ => ENNReal.ofReal (B ^ 2 + C)) := by
    filter_upwards [ae_restrict_mem hm,hlim] with x hx ht
    by_cases h : x ∈ K
    · rw [indicator_of_mem h]
      have hgrad : ‖gapBaseGradient S f x‖ ≤ B :=
        le_of_tendsto' ht.snd_nhds.norm fun n => (hb n x hx).2
      have hval : w x ≤ C := (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using hC x h)
      exact ENNReal.ofReal_le_ofReal (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hgrad 2) hval)
    have he : f =ᶠ[𝓝[S] x] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin,
        (hk.isClosed.isOpen_compl.eventually_mem h).filter_mono nhdsWithin_le_nhds] with y hy hyk
      by_contra hn
      exact hyk ⟨⟨y,hy⟩,subset_tsupport _ hn,rfl⟩
    have hz : gapBaseGradient S f x = 0 := by
      simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,he.fderivWithin_eq_of_mem hx,
        fderivWithin_const_apply,map_zero,inner_zero_right,zero_smul,sub_zero]
    rw [fluxEnergy,hz,he.self_of_nhdsWithin hx,norm_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,add_zero,ENNReal.ofReal_zero]
    exact zero_le
  refine (lintegral_mono_ae hdom).trans_lt ?_
  rw [lintegral_indicator hk.measurableSet,setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((Measure.restrict_le_self K).trans_lt harea)

end RemovableSingularityLean.IntrinsicFlux
