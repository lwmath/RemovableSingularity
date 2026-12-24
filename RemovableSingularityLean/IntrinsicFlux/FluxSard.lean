/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Regular levels of the interface restrictions

§5. The image of the differentiable critical set has measure
zero. A countable family of restrictions shares a full-measure set
of regular levels.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter MeasureTheory ContinuousLinearMap

theorem flux_ae_regular (f : ℝ → ℝ) :
    ∀ᵐ r : ℝ, ∀ t, DifferentiableAt ℝ f t → f t = r → deriv f t ≠ 0 := by
  let A := {t | DifferentiableAt ℝ f t ∧ deriv f t = 0}
  have h : volume (f '' A) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun t => toSpanSingleton ℝ (deriv f t))
      (fun _ ht => ht.1.hasDerivAt.hasFDerivAt.hasFDerivWithinAt) ?_
    intro t ht
    rw [det_toSpanSingleton, ht.2]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with r hr
  exact fun t ht he hz => hr ⟨t, ⟨ht, hz⟩, he⟩

theorem flux_ae_family (f : ℕ → ℝ → ℝ) :
    ∀ᵐ r : ℝ, ∀ n : ℕ, ∀ t, DifferentiableAt ℝ (f n) t → f n t = r → deriv (f n) t ≠ 0 :=
  ae_all_iff.mpr fun n => flux_ae_regular (f n)

end RemovableSingularityLean.IntrinsicFlux
