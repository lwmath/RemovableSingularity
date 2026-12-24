/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinExistence
public import RemovableSingularityLean.LocalGeometry.GraphUniqueness
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# Uniqueness at differentiability points of the distance

§2. The length of any regular branch touches the distance from
above at a minimizing endpoint. Its differential is the metric dual of
the terminal velocity. Equality of those velocities determines the
entire phase curve by backward uniqueness for the spray of a C² graph.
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

theorem IsMetricGraph.distance_le_ray (h : IsMetricGraph u U X S)
    (ht : 0 ≤ T) {z : ℝ → E × E} (hz : IsUnitGraphRay u U x y T z) : d y ≤ T := by
  have hb := h.intrinsic_le_time hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2 (right_mem_Icc.mpr ht)
  rw [hz.1, hz.2.1] at hb
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans (ENNReal.toReal_ofReal ht).le

theorem IsMetricGraph.fderiv_distance_of_minimizing_ray (h : IsMetricGraph u U X S)
    (hr : HasRegularGraphRays u U K x R) (ht : 0 < d y) (hlt : d y < R)
    (hd : DifferentiableAt ℝ (chartDistance S (X x) X) y)
    {z : ℝ → E × E} (hz : IsUnitGraphRay u K x y (d y) z) (w : E) :
    fderiv ℝ (chartDistance S (X x) X) y w =
      graphMetric (fderiv ℝ u y) (z (d y)).2 w := by
  obtain ⟨r, v, he, hc, _, hg, hb, _⟩ := hr ht hlt hz
  have hmax : IsLocalMax (fun q => d q - r q) y := by
    filter_upwards [hb] with q hq
    obtain ⟨hp, c, hsol, _⟩ := hq
    change d q - r q ≤ d y - r y
    rw [he, sub_self]
    exact sub_nonpos.mpr (h.distance_le_ray hp.le hsol)
  have heq := (hd.hasFDerivAt.sub (hc.differentiableAt (by decide)).hasFDerivAt).fderiv
  have hz' := hmax.fderiv_eq_zero
  change fderiv ℝ ((chartDistance S (X x) X) - r) y = 0 at hz'
  rw [heq, sub_eq_zero] at hz'
  rw [hz', hg]

omit [FiniteDimensional ℝ E] in
theorem graphMetric_left_ext {p : E →L[ℝ] ℝ} {a b : E}
    (h : ∀ v, graphMetric p a v = graphMetric p b v) : a = b := by
  have he : graphMetric p (a - b) (a - b) = 0 := by
    rw [graphMetric, inner_sub_left, map_sub, sub_mul]
    have he := h (a - b)
    rw [graphMetric, graphMetric, map_sub] at he
    linarith only [he]
  rw [graphMetric, real_inner_self_eq_norm_sq] at he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg (p (a - b))]

theorem IsMetricGraph.eqOn_minimizing_rays (h : IsMetricGraph u U X S)
    (hdim : Module.finrank ℝ E = 2) (hKU : K ⊆ U)
    (hr : HasRegularGraphRays u U K x R) (ht : 0 < d y) (hlt : d y < R)
    (hd : DifferentiableAt ℝ (chartDistance S (X x) X) y)
    {z w : ℝ → E × E} (hz : IsUnitGraphRay u K x y (d y) z)
    (hw : IsUnitGraphRay u K x y (d y) w) : EqOn z w (Icc 0 (d y)) := by
  have hv : (z (d y)).2 = (w (d y)).2 := graphMetric_left_ext fun v =>
    (h.fderiv_distance_of_minimizing_ray hr ht hlt hd hz v).symm.trans
      (h.fderiv_distance_of_minimizing_ray hr ht hlt hd hw v)
  exact eqOn_graph_integralCurve hdim h.1 h.2.1 (convex_Icc _ _) hz.2.2.1 hw.2.2.1
    (fun s hs => hKU (hz.2.2.2.1 s hs)) (fun s hs => hKU (hw.2.2.2.1 s hs))
    (right_mem_Icc.mpr ht.le) (Prod.ext (hz.2.1.trans hw.2.1.symm) hv)

end RemovableSingularityLean.LocalGeometry
