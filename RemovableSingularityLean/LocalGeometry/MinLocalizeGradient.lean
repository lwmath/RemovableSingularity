/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinLocalize
import RemovableSingularityLean.LocalGeometry.GraphUniqueness

/-!
# First variation along a single minimizing branch

§2 of `p:flow`. Compactness places all nearby minimizing rays in a single
inverse branch. Uniqueness for the graph spray identifies each such ray with
the branch solution, including its terminal velocity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d u : E → ℝ} {U K : Set E} {x y : E} {R : ℝ}

/-- The differential of the radial coordinate pairs with the terminal
velocity of every minimizing ray at each nearby endpoint. -/
theorem exists_local_minimizing_branch_gradient
    (hdim : Module.finrank ℝ E = 2) (ho : IsOpen U) (hcu : ContDiffOn ℝ 2 u U) (hKU : K ⊆ U)
    (hd : ContinuousAt d y) (hy : 0 < d y) (hyr : d y < R)
    (ha : IsCompact (graphRayEnds u K x R)) (hreg : HasRegularGraphRays u U K x R)
    (hex : ∀ᶠ q in 𝓝 y, ∃ z, IsUnitGraphRay u K x q (d q) z)
    (hu : ∀ z w, IsUnitGraphRay u K x y (d y) z → IsUnitGraphRay u K x y (d y) w →
      (z 0).2 = (w 0).2) :
    ∃ (r : E → ℝ) (v : E → E), ContDiffAt ℝ 2 r y ∧ ContDiffAt ℝ 1 v y ∧
      ∀ᶠ q in 𝓝 y, r q = d q ∧ (∃ z, IsUnitGraphRay u K x q (d q) z) ∧
        ∀ z, IsUnitGraphRay u K x q (d q) z → (z 0).2 = v q ∧
          ∀ w, fderiv ℝ r q w = graphMetric (fderiv ℝ u q) (z (d q)).2 w := by
  obtain ⟨z, hz⟩ := hex.self_of_nhds
  obtain ⟨r, v, _, hr, hv, _, hsol, hb⟩ := hreg hy hyr hz
  refine ⟨r, v, hr, hv, ?_⟩
  filter_upwards [hex, hsol, eventually_minimizing_rays_of_branch hd hy hyr ha hu hz hb]
    with q hq hbranch he
  obtain ⟨a, ha⟩ := hq
  have hrq := (he a ha).1
  refine ⟨hrq, ⟨a, ha⟩, ?_⟩
  intro b hbr
  have hbv := (he b hbr).2
  refine ⟨hbv, ?_⟩
  rw [hrq] at hbranch
  obtain ⟨hp, c, hc, hcv, hf⟩ := hbranch
  have h0 : c 0 = b 0 := Prod.ext (hc.1.trans hbr.1.symm) (hcv.trans hbv.symm)
  have heq := eqOn_graph_integralCurve hdim ho hcu (convex_Icc 0 (d q))
    hc.2.2.1 hbr.2.2.1 hc.2.2.2.1 (fun t ht => hKU (hbr.2.2.2.1 t ht))
    (left_mem_Icc.mpr hp.le) h0
  rw [← heq (right_mem_Icc.mpr hp.le)]
  exact hf

end RemovableSingularityLean.LocalGeometry
