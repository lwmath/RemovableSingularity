/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth approximation of a covector field on a compact set

A smooth partition of unity combines locally constant covectors.
The allowed values form a convex ball at each point of the compact
set and are unrestricted elsewhere.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology
open scoped ContDiff Manifold

theorem flux_smooth_covector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} (hk : IsCompact K)
    {f : X → E3 →L[ℝ] ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → E3 →L[ℝ] ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ ≤ ε := by
  let U := fun x => {w | x ∈ K → w ∈ Metric.ball (f x) ε}
  have hc (x : X) : Convex ℝ (U x) := (convex_ball (f x) ε).setOfPred_const_imp
  have hl (x : X) : ∃ w, ∀ᶠ y in 𝓝 x, w ∈ U y := by
    refine ⟨f x,?_⟩
    by_cases hx : x ∈ K
    · have hnear := (hf x hx).tendsto.eventually (Metric.ball_mem_nhds (f x) hε)
      filter_upwards [eventually_nhdsWithin_iff.mp hnear] with y hy
      exact fun hyK => Metric.mem_ball'.mpr (Metric.mem_ball.mp (hy hyK))
    · filter_upwards [hk.isClosed.isOpen_compl.eventually_mem hx] with y hy
      exact fun hyK => (hy hyK).elim
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ,X) (n := ⊤) hc hl
  refine ⟨g,g.contMDiff.contDiff,fun x hx => ?_⟩
  rw [← dist_eq_norm]
  exact (Metric.mem_ball.mp (hg x hx)).le

end RemovableSingularityLean.IntrinsicFlux
