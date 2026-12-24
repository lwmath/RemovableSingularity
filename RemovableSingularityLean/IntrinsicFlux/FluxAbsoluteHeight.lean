/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Absolute height of a normal graph

§5. The signed height has constant weak sign on a
relative neighborhood, including the case in which it vanishes
identically there. Its absolute value therefore has the same
tangential gradient norm at the base point.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace

theorem flux_absolute_height {S : Set E3} {p : E3} {ν : E3 → E3} {f g : E3 → ℝ}
    (hs : embedded_surface S) (hp : p ∈ S)
    (hν : ContinuousWithinAt ν S p ∧ ∀ᶠ z in 𝓝[S] p, euclideanUnitNormal S z (ν z))
    (hg : ContDiffAt ℝ 1 g p) (he : g =ᶠ[𝓝[S] p] f)
    (hz : f p = 0 → ∀ᶠ z in 𝓝[S] p, f z = 0) :
    let d := fun z => f z • ν z
    ContDiffWithinAt ℝ 1 d S p ∧ ContDiffWithinAt ℝ 1 (fun z => ‖d z‖) S p ∧
      ‖gapBaseGradient S (fun z => ‖d z‖) p‖ = ‖gapBaseGradient S g p‖ := by
  intro d
  obtain ⟨h,hh,hn⟩ := flux_normal_chart hs hp hν.1 hν.2
  have hc := (gap_local_normal_eventually hh).self_of_nhds.1
  have hf : ContDiffWithinAt ℝ 1 f S p := hg.contDiffWithinAt.congr_of_eventuallyEq_of_mem he.symm hp
  have hN : ContDiffWithinAt ℝ 1 ν S p := hc.contDiffWithinAt.congr_of_eventuallyEq_of_mem hn hp
  refine ⟨hf.smul hN,?_⟩
  have hnorm : ∀ᶠ z in 𝓝[S] p, ‖d z‖ = |g z| := by
    filter_upwards [hν.2,he] with z hunit heq
    rw [heq,show d z = f z • ν z from rfl,norm_smul,hunit.1,mul_one,Real.norm_eq_abs]
  have hsign : (∀ᶠ z in 𝓝[S] p, 0 ≤ g z) ∨ ∀ᶠ z in 𝓝[S] p, g z ≤ 0 := by
    have ht : Tendsto g (𝓝[S] p) (𝓝 (g p)) := hg.continuousAt.continuousWithinAt
    rcases lt_trichotomy 0 (g p) with hpos|hzero|hneg
    · exact Or.inl (ht.eventually (le_mem_nhds hpos))
    · left
      filter_upwards [he,hz ((he.self_of_nhdsWithin hp).symm.trans hzero.symm)] with z h₁ h₂
      exact (h₁.trans h₂).ge
    exact Or.inr (ht.eventually (ge_mem_nhds hneg))
  have hrep : ∃ G : E3 → ℝ, ContDiffAt ℝ 1 G p ∧ (fun z => ‖d z‖) =ᶠ[𝓝[S] p] G ∧
      ‖gapBaseGradient S G p‖ = ‖gapBaseGradient S g p‖ := by
    rcases hsign with hpos|hneg
    · refine ⟨g,hg,?_,rfl⟩
      filter_upwards [hnorm,hpos] with z hn hz
      exact hn.trans (abs_of_nonneg hz)
    refine ⟨-g,hg.neg,?_,?_⟩
    · filter_upwards [hnorm,hneg] with z hn hz
      exact hn.trans (abs_of_nonpos hz)
    have hgrad : gradient (-g) p = -gradient g p := by rw [gradient,gradient,fderiv_neg,map_neg]
    rw [higher_gradient_local (ζ := -g) hs hp hh (hg.neg.differentiableAt one_ne_zero),
      higher_gradient_local hs hp hh (hg.differentiableAt one_ne_zero),hgrad,inner_neg_right,
      neg_smul,neg_sub_neg,norm_sub_rev]
  obtain ⟨G,hG,hEq,hgrad⟩ := hrep
  refine ⟨hG.contDiffWithinAt.congr_of_eventuallyEq_of_mem hEq hp,?_⟩
  simpa only [gapBaseGradient,gapTangentialGradient,gradientWithin,hEq.fderivWithin_eq_of_mem hp]
    using hgrad

end RemovableSingularityLean.IntrinsicFlux
