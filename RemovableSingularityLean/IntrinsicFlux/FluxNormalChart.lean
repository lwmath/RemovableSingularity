/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
import RemovableSingularityLean.OneSidedCurvature.TubeEnergySign
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# A local equation for a prescribed unit normal

Continuity at the base point fixes the sign of the local unit normal
on a relative neighborhood. Negating the defining function reverses
that sign and preserves its zero set.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria NormedSpace

/-- Choose the sign of a local equation to match a given continuous unit normal. -/
theorem flux_normal_chart {S : Set E3} {x : E3} {ν : E3 → E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hc : ContinuousWithinAt ν S x)
    (hn : ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) :
    ∃ g : E3 → ℝ, defines_surface_at 2 g S x ∧ ν =ᶠ[𝓝[S] x] gapLocalNormal g := by
  obtain ⟨g,hg⟩ := hs x hx
  have he := gap_normal_eventuallyEq_or_neg hx hc
    (gap_local_normal_eventually hg).self_of_nhds.1.continuousAt.continuousWithinAt
    hn (tube_energy_normal hg)
  rcases he with h | h
  · exact ⟨g,hg,h⟩
  have hd : ContDiffAt ℝ 2 g x := hg.1.contDiffAt
  refine ⟨-g,⟨hd.neg.contMDiffAt,?_,?_⟩,?_⟩
  · have hne := hg.2.1
    rw [mfderiv_eq_fderiv] at hne ⊢
    rw [fderiv_neg]
    exact neg_ne_zero.mpr hne
  · filter_upwards [hg.2.2] with y hy
    rwa [Pi.neg_apply, neg_eq_zero]
  · filter_upwards [h] with y hy
    rw [hy, Pi.neg_apply]
    simp only [gapLocalNormal, gradient, fderiv_neg, map_neg, normalize_neg]

end RemovableSingularityLean.IntrinsicFlux
