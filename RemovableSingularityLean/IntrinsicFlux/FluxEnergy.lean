/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Integrability of the ray energy

§5. On the open segment the Lipschitz bound controls
the derivative, so the absolutely continuous test has integrable
squared derivative. The remaining factors are continuous up to the ends.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped NNReal

theorem flux_energy {l T H : ℝ} {j K f : ℝ → ℝ} {L : ℝ≥0}
    (hlt : l ≤ T) (hj : ContinuousOn j (Icc l T)) (hK : ContinuousOn K (Icc l T))
    (hf : LipschitzOnWith L f (Icc l T)) :
    IntervalIntegrable (fun t => j t * (256 * (deriv f t) ^ 2 +
      (16 * |K t| + 136 * H) * (f t) ^ 2)) volume l T ∧
    ∀ᵐ t ∂volume.restrict (Ioo l T), DifferentiableAt ℝ f t := by
  have hc : AbsolutelyContinuousOnInterval f l T :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rw [uIcc_of_le hlt]; exact hf)
  have hs : IntervalIntegrable (fun t => (deriv f t) ^ 2) volume l T := by
    have hd : IntegrableOn (deriv f) (Ioo l T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt).mp hc.intervalIntegrable_deriv
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlt]
    simp only [sq]
    refine Integrable.mul_bdd (c := L) hd hd.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hf
  have hv : ContinuousOn (fun t => (16 * |K t| + 136 * H) * (f t) ^ 2) (Icc l T) :=
    ((continuousOn_const.mul hK.abs).add continuousOn_const).mul (hf.continuousOn.pow 2)
  refine ⟨((hs.const_mul 256).add (hv.intervalIntegrable_of_Icc hlt)).continuousOn_mul
    (by rwa [uIcc_of_le hlt]),?_⟩
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hc.ae_differentiableAt] with t hd ht
  exact hd (by rw [uIcc_of_le hlt]; exact Ioo_subset_Icc_self ht)

end RemovableSingularityLean.IntrinsicFlux
