/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Ring

/-!
# Continuity of the mean along a moving endpoint

The interpolated endpoint stays in the closed bias interval. A compact
neighborhood in the base gives a uniform bound, so continuity of the
endpoint is needed only at the given base point.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set MeasureTheory
open scoped Topology

theorem band_endpoint_mean {f : E3 → ℝ → ℝ} {a : E3 → ℝ} {x : E3} {U : Set E3}
    (hU : U ∈ 𝓝 x) (hc : ContinuousOn (Function.uncurry f) (U ×ˢ Icc (1/4:ℝ) (3/4)))
    (ha : ContinuousAt a x) (hr : ∀ z, a z ∈ Icc (1/4:ℝ) (3/4)) :
    ContinuousAt (fun z => ∫ t in (0:ℝ)..1, f z ((a z - a x) * t + a x)) x := by
  let I := Icc (1/4 : ℝ) (3/4)
  let b := fun (z : E3) (t : ℝ) => (a z - a x) * t + a x
  have hb (z : E3) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : b z t ∈ I := by
    have he : b z t = (1-t) • a x + t • a z := by
      simp only [b, smul_eq_mul]
      ring
    rw [he]
    exact convex_Icc (1/4:ℝ) (3/4) (hr x) (hr z)
      (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel _ _)
  obtain ⟨K, hK, hsub, hk⟩ := LocallyCompactSpace.local_compact_nhds _ _ hU
  obtain ⟨C, hC⟩ := (hk.prod isCompact_Icc).bddAbove_image
    (hc.norm.mono (prod_mono hsub Subset.rfl))
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ ?_ ?_
  · filter_upwards [hU] with z hz
    have ht : Continuous (fun t => (z, b z t)) :=
      continuous_const.prodMk ((continuous_const.mul continuous_id).add continuous_const)
    exact (hc.comp ht.continuousOn (fun t ht => ⟨hz, hb z t ht⟩)).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [hK] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC (mem_image_of_mem _ (mk_mem_prod hz (hb z t ht)))
  · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hz : ContinuousAt (fun z => (z, b z t)) x :=
    continuousAt_id.prodMk (((ha.sub continuousAt_const).mul continuousAt_const).add
      continuousAt_const)
  have hmap : MapsTo (fun z => (z, b z t)) U (U ×ˢ I) := fun z h => ⟨h, hb z t ht⟩
  exact ((hc (x, b x t) ⟨mem_of_mem_nhds hU, hb x t ht⟩).comp
    (f := fun z => (z, b z t)) (x := x) hz.continuousWithinAt hmap).continuousAt hU

end RemovableSingularityLean.Weights
