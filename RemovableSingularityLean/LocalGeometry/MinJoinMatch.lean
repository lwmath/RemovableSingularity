/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinJoin
public import RemovableSingularityLean.LocalGeometry.MinGraph
import RemovableSingularityLean.LocalGeometry.MinContain
import RemovableSingularityLean.LocalGeometry.MinTerminal
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Matching velocities at a minimizing join

§2 of `p:flow`. Near a common endpoint the sum of the two regular radial
coordinates bounds the intrinsic distance from above. Equality there forces
the sum of their differentials to vanish. The second radial coordinate is
based at the far endpoint, so its differential uses the reversed velocity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter OneSidedCurvature
open scoped Topology

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {U K : Set E} {X : E → Space} {S : Set Space}
  {x y w : E} {z z' : ℝ → E × E} {a b R : ℝ}

private theorem intrinsic_le_unit_ray (h : IsMetricGraph u U X S)
    (ha : 0 < a) (hz : IsUnitGraphRay u U x y a z) :
    intrinsicEDist S (X x) (X y) ≤ ENNReal.ofReal a := by
  have hb := h.intrinsic_le_time hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2 (right_mem_Icc.mpr ha.le)
  rwa [hz.1, hz.2.1] at hb

/-- Two consecutive unit rays realizing the intrinsic distance have matching
velocities if both admit regular inverse branches at the joining point. -/
theorem match_unit_rays (h : IsMetricGraph u U X S)
    (ra : HasRegularGraphRays u U K x R) (rb : HasRegularGraphRays u U K w R)
    (ha : a ∈ Ioo 0 R) (hb : b ∈ Ioo 0 R)
    (hz : IsUnitGraphRay u K x y a z) (hw : IsUnitGraphRay u K y w b z')
    (he : intrinsicEDist S (X x) (X w) = ENNReal.ofReal (a + b)) :
    (z a).2 = (z' 0).2 := by
  obtain ⟨r, _, hr, hcr, _, hgr, hbr, _⟩ := ra ha.1 ha.2 hz
  obtain ⟨s, _, hs, hcs, _, hgs, hbs, _⟩ := rb hb.1 hb.2 (reverse_unit_ray hw)
  have hmin : IsLocalMin (fun q => r q + s q) y := by
    filter_upwards [hbr, hbs] with q hq hq'
    obtain ⟨hp, c, hc, _⟩ := hq
    obtain ⟨hp', c', hc', _⟩ := hq'
    change r y + s y ≤ r q + s q
    rw [hr, hs, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg hp.le hp'.le),
      ENNReal.ofReal_add hp.le hp'.le, ← he]
    refine (intrinsicEDist_triangle S (X x) (X q) (X w)).trans
      (add_le_add (intrinsic_le_unit_ray h hp hc) ?_)
    rw [intrinsicEDist_comm]
    exact intrinsic_le_unit_ray h hp' hc'
  have hd := hmin.fderiv_eq_zero
  rw [fderiv_fun_add (hcr.differentiableAt (by decide)) (hcs.differentiableAt (by decide))] at hd
  refine graphMetric_left_ext (p := fderiv ℝ u y) fun v => ?_
  have hv := DFunLike.congr_fun hd v
  rw [add_apply, zero_apply, hgr, hgs] at hv
  simpa only [sub_self, ← graphMetricForm_apply, map_neg, neg_apply,
    ← sub_eq_add_neg, sub_eq_zero] using hv

end RemovableSingularityLean.LocalGeometry
