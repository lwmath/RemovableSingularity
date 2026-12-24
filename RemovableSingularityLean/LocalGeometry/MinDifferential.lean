/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinTerminal
public import RemovableSingularityLean.LocalGeometry.MinSubsegment
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Terminal velocities for minimizing segments of arbitrary length

§2. Cut off a regular terminal piece, allowing conjugate points
on the original ray. Its radial coordinate plus the fixed prefix length
supports the distance from above. Compactness of the given segment alone
suffices for this argument.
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

/-- At a differentiability point the distance differential is the metric
dual of the terminal velocity, without any radius hypothesis. -/
theorem IsMetricGraph.fderiv_distance_of_minimizing_segment (h : IsMetricGraph u U X S)
    (hdim : Module.finrank ℝ E = 2) (ht : 0 < T)
    (he : intrinsicEDist S (X x) (X y) = ENNReal.ofReal T)
    (hd : DifferentiableAt ℝ (chartDistance S (X x) X) y)
    {z : ℝ → E × E} (hz : IsUnitGraphRay u U x y T z) (v : E) :
    fderiv ℝ (chartDistance S (X x) X) y v =
      graphMetric (fderiv ℝ u y) (z T).2 v := by
  let L := (fun t => (z t).1) '' Icc 0 T
  have hk : IsCompact L := isCompact_Icc.image_of_continuousOn hz.2.2.1.continuousOn.fst
  have hu : L ⊆ U := image_subset_iff.mpr (fun t h' => hz.2.2.2.1 t h')
  have hz' : IsUnitGraphRay u L x y T z :=
    ⟨hz.1, hz.2.1, hz.2.2.1, fun t h' => mem_image_of_mem _ h', hz.2.2.2.2⟩
  obtain ⟨δ, hδ, _, hreg⟩ := exists_subsegment_radius h hdim hk hu ht
  obtain ⟨a, ha, hsmall⟩ := exists_between (lt_min ht hδ)
  obtain ⟨hat, har⟩ := lt_min_iff.mp hsmall
  obtain ⟨w, hw, hvel⟩ := tail_unit_ray hz' ⟨ha.le, hat.le⟩
  obtain ⟨r, _, hr, hc, _, hg, hb, _⟩ := hreg _ ha har hw
  have hpre := h.intrinsic_le_time hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2
    (show T - a ∈ Icc 0 T from ⟨sub_nonneg.mpr hat.le, sub_le_self _ ha.le⟩)
  rw [hz.1] at hpre
  have hdist : d y = T := by rw [chartDistance, he, ENNReal.toReal_ofReal ht.le]
  have hmax : IsLocalMax (fun q => d q - r q) y := by
    filter_upwards [hb] with q hq
    obtain ⟨hp, c, hsol, _⟩ := hq
    have htail := h.intrinsic_le_time hsol.2.2.1 hsol.2.2.2.1 hsol.2.2.2.2
      (right_mem_Icc.mpr hp.le)
    rw [hsol.1, hsol.2.1] at htail
    have hle := (intrinsicEDist_triangle S (X x) _ (X q)).trans (add_le_add hpre htail)
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hat.le) hp.le] at hle
    change d q - r q ≤ d y - r y
    rw [hdist, hr, sub_le_iff_le_add]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
      (ENNReal.toReal_ofReal (add_nonneg (sub_nonneg.mpr hat.le) hp.le)).le
  have heq := (hd.hasFDerivAt.sub (hc.differentiableAt (by decide)).hasFDerivAt).fderiv
  have hx := hmax.fderiv_eq_zero
  change fderiv ℝ ((chartDistance S (X x) X) - r) y = 0 at hx
  rw [heq, sub_eq_zero] at hx
  rw [hx, hg, hvel]

/-- At differentiability points any two minimizing unit segments coincide
in position and velocity throughout their common time interval. -/
theorem IsMetricGraph.eqOn_minimizing_segments (h : IsMetricGraph u U X S)
    (hdim : Module.finrank ℝ E = 2) (ht : 0 < T)
    (he : intrinsicEDist S (X x) (X y) = ENNReal.ofReal T)
    (hd : DifferentiableAt ℝ (chartDistance S (X x) X) y)
    {z w : ℝ → E × E} (hz : IsUnitGraphRay u U x y T z)
    (hw : IsUnitGraphRay u U x y T w) : EqOn z w (Icc 0 T) := by
  have hv : (z T).2 = (w T).2 := graphMetric_left_ext fun v =>
    (h.fderiv_distance_of_minimizing_segment hdim ht he hd hz v).symm.trans
      (h.fderiv_distance_of_minimizing_segment hdim ht he hd hw v)
  exact eqOn_graph_integralCurve hdim h.1 h.2.1 (convex_Icc _ _) hz.2.2.1 hw.2.2.1
    hz.2.2.2.1 hw.2.2.2.1 (right_mem_Icc.mpr ht.le) (Prod.ext (hz.2.1.trans hw.2.1.symm) hv)

end RemovableSingularityLean.LocalGeometry
