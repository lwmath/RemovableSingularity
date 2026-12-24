/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Vector increments on closed arcs

§5. A continuous majorant controls the derivative
on the interior. Values of the velocity at the endpoints do not
affect its integral.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory

theorem flux_arc_ftc {F V : ℝ → E3} {b : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hf : ContinuousOn F (Icc a c)) (hb : ContinuousOn b (Icc a c))
    (hd : ∀ t ∈ Ioo a c, HasDerivAt F (V t) t ∧ ‖V t‖ ≤ b t) :
    IntegrableOn V (Ioc a c) ∧ (∫ t in Ioc a c, V t) = F c - F a := by
  have hm : ∀ᵐ t ∂volume.restrict (Ioc a c), t ∈ Ioo a c := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hi : IntegrableOn V (Ioc a c) := by
    refine Integrable.mono' (hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((stronglyMeasurable_deriv F).aestronglyMeasurable.congr ?_) ?_
    · filter_upwards [hm] with t ht
      exact (hd t ht).1.deriv
    filter_upwards [hm] with t ht
    exact (hd t ht).2
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_of_le hac]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac hf (fun t ht => (hd t ht).1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mpr hi)

end RemovableSingularityLean.IntrinsicFlux
