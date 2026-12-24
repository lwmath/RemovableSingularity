/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinTerminal
public import RemovableSingularityLean.LocalGeometry.MinLocalizeGradient
public import RemovableSingularityLean.LocalGeometry.MinDistanceLocalRegular

/-!
# A single minimizing branch in a neighborhood

§2. The domain in the conclusion is the full chart. Compactness
localizes the entire minimizing fiber, including other directions which
were not initially in the chosen inverse neighborhood.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open OneSidedCurvature
open scoped ENNReal NNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {u : E → ℝ} {U K : Set E} {X : E → Space} {S : Set Space}
  {x y : E} {R T : ℝ}

local notation "d" => chartDistance S (X x) X

/-- A C² radial coordinate and a C¹ initial velocity field for the unique
minimizing rays, measured using the surface distance. -/
@[expose] def HasMinimizingBranch (u : E → ℝ) (U : Set E) (X : E → Space)
    (S : Set Space) (x y : E) : Prop :=
  let D := chartDistance S (X x) X
  ∃ (r : E → ℝ) (v : E → E), ContDiffAt ℝ 2 r y ∧ ContDiffAt ℝ 1 v y ∧
    ∀ᶠ q in 𝓝 y, q ∈ U ∧ 0 < r q ∧ r q = D q ∧
      intrinsicEDist S (X x) (X q) = ENNReal.ofReal (r q) ∧
      ∃ z, IsUnitGraphRay u U x q (r q) z ∧ (z 0).2 = v q ∧
        (∀ w, fderiv ℝ r q w = graphMetric (fderiv ℝ u q) (z (r q)).2 w) ∧
        ∀ c, IsUnitGraphRay u U x q (r q) c → EqOn c z (Icc 0 (r q))

theorem IsMetricGraph.nearby_minimizers (h : IsMetricGraph u U X S)
    (hd : Module.finrank ℝ E = 2) (hx : x ∈ U) (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : GraphBallInside X S x R K) (hr : HasRegularGraphRays u U K x R)
    (hy : y ∈ U) (hne : y ≠ x)
    (ht : intrinsicEDist S (X x) (X y) < ENNReal.ofReal R) :
    ∀ᶠ q in 𝓝 y, q ∈ U ∧ 0 < d q ∧ d q < R ∧
      intrinsicEDist S (X x) (X q) = ENNReal.ofReal (d q) ∧
      ∃ z, IsUnitGraphRay u K x q (d q) z := by
  have hb := isOpen_shortGraphBall h.1 h.2.2.1 h.2.2.2.1 (X x) R
  filter_upwards [hb.eventually_mem (show y ∈ _ from ⟨hy, ht⟩),
    eventually_ne_nhds hne] with q hq hq'
  obtain ⟨hp, hl, he⟩ := h.distance_pos_lt hx hq.1 hq' hq.2
  exact ⟨hq.1, hp, hl, he, h.exists_minimizing_ray hd hx hk hKU hi hr hq.1 hq' hq.2⟩

theorem IsMetricGraph.hasMinimizingBranch (h : IsMetricGraph u U X S)
    (hd : Module.finrank ℝ E = 2) (hx : x ∈ U) (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : GraphBallInside X S x R K) (hr : HasRegularGraphRays u U K x R)
    (hy : y ∈ U) (hne : y ≠ x)
    (ht : intrinsicEDist S (X x) (X y) < ENNReal.ofReal R)
    (hdiff : DifferentiableAt ℝ (chartDistance S (X x) X) y) :
    HasMinimizingBranch u U X S x y := by
  obtain ⟨hp, hl, _⟩ := h.distance_pos_lt hx hy hne ht
  have ha := isCompact_graphRayEnds h.1 h.2.1 hk hKU (hp.trans hl) x
  have hex := h.nearby_minimizers hd hx hk hKU hi hr hy hne ht
  obtain ⟨r, v, hc, hv, hf⟩ := exists_local_minimizing_branch_gradient hd h.1 h.2.1 hKU
    hdiff.continuousAt hp hl ha hr (hex.mono fun _ hq => hq.2.2.2.2)
    (fun _ _ hz hw => congrArg Prod.snd
      (h.eqOn_minimizing_rays hd hKU hr hp hl hdiff hz hw (left_mem_Icc.mpr hp.le)))
  refine ⟨r, v, hc, hv, ?_⟩
  filter_upwards [hex, hf] with q hq he
  obtain ⟨hU, hp', hl', heq, z, hz⟩ := hq
  obtain ⟨hrq, _, hall⟩ := he
  obtain ⟨hiv, hg⟩ := hall z hz
  rw [hrq]
  refine ⟨hU, hp', rfl, heq, z, ⟨hz.1, hz.2.1, hz.2.2.1,
    fun s hs => hKU (hz.2.2.2.1 s hs), hz.2.2.2.2⟩, hiv, hg, ?_⟩
  intro c hsol
  have hcv := (hall c (h.ray_in_compact hKU hi ⟨hp'.le, hl'.le⟩ hsol)).1
  exact eqOn_graph_integralCurve hd h.1 h.2.1 (convex_Icc _ _) hsol.2.2.1 hz.2.2.1
    hsol.2.2.2.1 (fun s hs => hKU (hz.2.2.2.1 s hs)) (left_mem_Icc.mpr hp'.le)
    (Prod.ext (hsol.1.trans hz.1.symm) (hcv.trans hiv.symm))

end RemovableSingularityLean.LocalGeometry
