/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Summing weights on a family of bounded overlap

At a fixed point, the sum of the weighted indicators is the weight
times the number of patches through the point.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

theorem flux_weight_sum {S : Set E3} {P : Finset E3} {Y : E3 → Set E3} {N : ℕ}
    {W : E3 → ℝ≥0∞} (hm : AEMeasurable W ((surfaceMeasure E3).restrict S))
    (hY : ∀ p ∈ P, MeasurableSet (Y p) ∧ Y p ⊆ S)
    (hN : ∀ (x : E3) (Q : Finset E3), Q ⊆ P → (∀ p ∈ Q, x ∈ Y p) → Q.card ≤ N) :
    (∑ p ∈ P, ∫⁻ y in Y p, W y ∂surfaceMeasure E3) ≤
      (N : ℝ≥0∞) * ∫⁻ y in S, W y ∂surfaceMeasure E3 := by
  classical
  let μ := (surfaceMeasure E3).restrict S
  let V := fun p => (Y p).indicator W
  have hV (p) (hp : p ∈ P) : AEMeasurable (V p) μ := hm.indicator (hY p hp).1
  have he : (∑ p ∈ P, ∫⁻ y in Y p, W y ∂surfaceMeasure E3) = ∫⁻ y, ∑ p ∈ P, V p y ∂μ := by
    rw [lintegral_finsetSum' P hV]
    refine Finset.sum_congr rfl fun p hp => ?_
    unfold V μ
    rw [lintegral_indicator (hY p hp).1, Measure.restrict_restrict_of_subset (hY p hp).2]
  rw [he, ← lintegral_const_mul'' _ hm]
  refine lintegral_mono fun x => ?_
  let Q := P.filter fun p => x ∈ Y p
  have hc : Q.card ≤ N := hN x Q (Finset.filter_subset _ _)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  calc
    (∑ p ∈ P, V p x) = ∑ _ ∈ Q, W x := by
      unfold Q
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : x ∈ Y p <;> simp [V,hp]
    _ = (Q.card : ℝ≥0∞) * W x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ≥0∞) * W x := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) zero_le

end RemovableSingularityLean.IntrinsicFlux
