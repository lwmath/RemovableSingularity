/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import Mathlib.Tactic.Linarith

/-!
# Regularity of a prescribed normal along the fan

§5. Unit speed keeps the fan inside the half ball. There a
local defining equation represents the chosen normal on the surface,
so composition with the fan is continuously differentiable.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria

local notation "Q" => ℝ × ℝ

theorem flux_fan_normal {S : Set E3} {A : Q → E3 × E3} {ν : E3 → E3} {d δ : ℝ} {p : E3}
    (hs : embedded_surface S)
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hδ : 0 < δ) (hd : d ≤ 1/8) (hp : ‖p‖ < 1/4) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ θ, (A (0,θ)).1 = p) {q : Q} (hq : q.1 ∈ Ioo 0 (2*d)) :
    (A q).1 ∈ S ∩ closedBall (0 : E3) (1/2) ∧ ContDiffAt ℝ 1 (fun z => ν (A z).1) q := by
  have hi : q.1 ∈ Ioo (-δ) (2*d) := ⟨(neg_lt_zero.mpr hδ).trans hq.1,hq.2⟩
  have hx : (A q).1 ∈ S ∩ closedBall (0 : E3) (1/2) := by
    have h := mass_unit_distance (γ := fun t => (A (t,q.2)).1) (V := fun t => (A (t,q.2)).2)
      hq.1.le (fun t ht => (hA t ⟨(neg_lt_zero.mpr hδ).trans_le ht.1,ht.2.trans_lt hq.2⟩ q.2).1)
    rw [h0] at h
    have hdist := (edist_le_intrinsicEDist _ _ _).trans h
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hq.1.le, dist_comm] at hdist
    refine ⟨(hA _ hi q.2).1.1, mem_closedBall.mpr ((dist_triangle _ p _).trans ?_)⟩
    rw [dist_zero_right]
    linarith only [hdist,hp,hq.2,hd]
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx.1 (hν _ hx).1 (hν _ hx).2
  have hc : ContDiffAt ℝ 1 (fun z => (A z).1) q := (hA _ hi q.2).2.fst
  have ht : Tendsto (fun z => (A z).1) (𝓝 q) (𝓝[S] (A q).1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt,?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hi)]
      with z hz
    exact (hA z.1 hz z.2).1.1
  have hcomp := ContDiffAt.comp (g := gapLocalNormal g) q
    (gap_local_normal_eventually hg).self_of_nhds.1 hc
  exact ⟨hx,hcomp.congr_of_eventuallyEq (ht.eventually he)⟩

end RemovableSingularityLean.IntrinsicFlux
