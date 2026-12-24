/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialMeasure
public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
import RemovableSingularityLean.OneSidedCurvature.HigherLipApprox
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.SVLimit
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

/-!
# Compact surface tests for radial area

§7. The same approximation works for the
mass, tilt and energy. Only the common compact support needs finite
area, even if the whole surface accumulates at the puncture.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Filter Topology MeasureTheory Metric LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped ENNReal ContDiff

local notation "μ" => surfaceMeasure E3

/-- Conversion between radial area and ordinary surface area for signed integrals. -/
theorem full_turn_radial_change {S : Set E3} (hm : MeasurableSet S) (f : E3 → ℝ) :
    (IntegrableOn f S radialMeasure ↔ IntegrableOn (fun x => ‖x‖ ^ (-2 : ℝ) * f x) S μ) ∧
    (∫ x in S, f x ∂radialMeasure) = ∫ x in S, ‖x‖ ^ (-2 : ℝ) * f x ∂μ := by
  let d := fun x : E3 => ENNReal.ofReal (‖x‖ ^ (-2 : ℝ))
  have hd : Measurable d := (measurable_norm.pow_const (-2 : ℝ)).ennreal_ofReal
  have hf : ∀ᵐ x ∂(μ).restrict S, d x < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (d x).toReal • f x) = fun x => ‖x‖ ^ (-2 : ℝ) * f x := by
    funext x
    dsimp only [d]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg x) _), smul_eq_mul]
  rw [IntegrableOn, IntegrableOn, radialMeasure, restrict_withDensity hm,
    integrable_withDensity_iff_integrable_smul' hd hf,
    integral_withDensity_eq_integral_toReal_smul hd hf, he]
  exact ⟨Iff.rfl, rfl⟩

private theorem full_turn_compact {k S : Set E3} (hs : embedded_surface S)
    (h₀ : ∀ x ∈ S, x ≠ 0) (hk : IsCompact k) (hks : k ⊆ S) (C : ℝ) :
    Integrable (k.indicator fun _ => C) (radialMeasure.restrict S) := by
  have harea : μ k < ⊤ := by
    refine finite_area_of_compact_c1 ?_ hk hks
    intro x hx
    obtain ⟨g,hg⟩ := hs x hx
    exact ⟨g,hg.1.of_le (by norm_num),hg.2⟩
  apply (integrable_indicator_iff hk.measurableSet).mpr
  refine IntegrableOn.mono_measure ?_ Measure.restrict_le_self
  apply ((full_turn_radial_change hk.measurableSet _).1).mpr
  have hc : ContinuousOn (fun x : E3 => ‖x‖ ^ (-2 : ℝ)) k :=
    continuous_norm.continuousOn.rpow_const
      (fun x hx => .inl (norm_ne_zero_iff.mpr (h₀ x (hks hx))))
  exact sv_integrable hk.measurableSet harea (hc.mul continuousOn_const)
    hk (Subset.refl _) (fun _ hx _ => hx)

/-- One sequence of compact ambient approximants with convergence of all
continuous first-order densities vanishing on the zero jet. -/
theorem full_turn_lip_approx {S U : Set E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (ho : IsOpen U) (hu : S ⊆ U) (h₀ : (0 : E3) ∉ U)
    (hl : ∃ B, LipschitzOnWith B f S) (hk : HasCompactSupport (S.domRestrict f)) :
    ∃ v : ℕ → E3 → ℝ,
      (∀ n, ContDiff ℝ 1 (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ U) ∧
      ∀ J : E3 × (ℝ × E3) → ℝ, ContinuousOn J (S ×ˢ univ) → (∀ x ∈ S, J (x,0) = 0) →
        let T := fun (u : E3 → ℝ) x => J (x,u x,gapBaseGradient S u x)
        (∀ n, IntegrableOn (T (v n)) S radialMeasure) ∧ IntegrableOn (T f) S radialMeasure ∧
          Tendsto (fun n => ∫ x in S, T (v n) x ∂radialMeasure) atTop
            (𝓝 (∫ x in S, T f x ∂radialMeasure)) := by
  obtain ⟨v,k,B,hc,hks,hv,hz,hb,ht⟩ := higher_lip_approx hs ho hu hl hk
  refine ⟨v,hv,?_⟩
  intro J hJ hJ₀ T
  have hm := measurableSet_gap_surface hs
  have hmeas (n) : AEStronglyMeasurable (T (v n)) (radialMeasure.restrict S) :=
    (hJ.comp (continuousOn_id.prodMk ((hv n).1.continuous.continuousOn.prodMk
      (higher_gradient_continuous hs (hv n).1))) (fun _ hx => ⟨hx,mem_univ _⟩))
      |>.aestronglyMeasurable hm
  obtain ⟨C,hC⟩ := (hc.prod (isCompact_closedBall (0 : ℝ × E3) B)).exists_bound_of_continuousOn
    (hJ.mono (prod_mono hks (subset_univ _)))
  let M := k.indicator fun _ => C
  have hi : Integrable M (radialMeasure.restrict S) :=
    full_turn_compact hs (fun _ hx he => h₀ (he ▸ hu hx)) hc hks C
  have hdom (n) : ∀ᵐ x ∂radialMeasure.restrict S, ‖T (v n) x‖ ≤ M x := by
    filter_upwards [ae_restrict_mem hm] with x hx
    by_cases h : x ∈ k
    · rw [show M x = C from indicator_of_mem h _]
      apply hC (x,v n x,gapBaseGradient S (v n) x) ⟨h,?_⟩
      rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      exact hb n x hx
    have he : v n =ᶠ[𝓝[S] x] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hc.isClosed.isOpen_compl.mem_nhds h)] with y hy hyk
      exact hz n y hy hyk
    have hg : gapBaseGradient S (v n) x = 0 := by
      simp only [gapBaseGradient, gapTangentialGradient, gradientWithin, he.fderivWithin_eq_of_mem hx,
        fderivWithin_const_apply, map_zero, inner_zero_right, zero_smul, sub_zero]
    unfold T
    rw [hz n x hx h, hg, show ((0 : ℝ),(0 : E3)) = 0 from rfl, hJ₀ x hx, norm_zero,
      show M x = 0 from indicator_of_notMem h _]
  have hlim : ∀ᵐ x ∂radialMeasure.restrict S,
      Tendsto (fun n => T (v n) x) atTop (𝓝 (T f x)) := by
    rw [radialMeasure, restrict_withDensity hm]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ht, ae_restrict_mem hm] with x htx hx
    have h : Tendsto (fun n => (x,v n x,gapBaseGradient S (v n) x)) atTop
        (𝓝[S ×ˢ univ] (x,f x,gapBaseGradient S f x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds htx,
        Eventually.of_forall fun _ => ⟨hx,mem_univ _⟩⟩
    exact (hJ _ ⟨hx,mem_univ _⟩).tendsto.comp h
  exact ⟨fun n => hi.mono' (hmeas n) (hdom n),
    ⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim,
      hasFiniteIntegral_of_dominated_convergence hi.hasFiniteIntegral hdom hlim⟩,
    tendsto_integral_of_dominated_convergence M hmeas hi hdom hlim⟩

end RemovableSingularityLean.StableRemoval
