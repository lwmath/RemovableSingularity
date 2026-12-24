/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftHit
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Weighted crossings during a shift

§5. Sum first over all walks ending at each fixed crossing.
The total length of their starting sets is bounded by the shift time,
with every repeated visit counted.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

variable {ι : Type}

/-- Total cost of all crossings before time T, counted with multiplicity. -/
@[expose] noncomputable def fluxShiftCost (L : ι → ℝ) (R : ι → ι → Prop) (T : ℝ)
    (w : ι → ℝ≥0∞) (i : ι) (x : ℝ) : ℝ≥0∞ :=
  ∑' j, ∑' p : List ι, {u | FluxShiftHit L R T p i j u}.indicator (fun _ => w j) x

variable [Countable ι]

theorem flux_shift_cost_measurable (L : ι → ℝ) (R : ι → ι → Prop) (T : ℝ)
    (w : ι → ℝ≥0∞) (i : ι) : Measurable (fluxShiftCost L R T w i) :=
  Measurable.tsum fun j => Measurable.tsum fun p =>
    measurable_const.indicator (flux_shift_hit_measurable L R T p i j)

theorem flux_shift_hit_sum {L : ι → ℝ} {R : ι → ι → Prop}
    (h₂ : ∀ i j k, R i k → R j k → i = j) (T : ℝ) (w : ι → ℝ≥0∞) :
    (∑' i, ∫⁻ x in Ioo 0 (L i), fluxShiftCost L R T w i x) ≤
      ENNReal.ofReal T * ∑' j, w j := by
  let F := fun i j (p : List ι) =>
    {u | FluxShiftHit L R T p i j u}.indicator (fun _ => w j)
  have hm (i j p) : Measurable (F i j p) :=
    measurable_const.indicator (flux_shift_hit_measurable L R T p i j)
  calc
    _ ≤ ∑' i, ∫⁻ x, fluxShiftCost L R T w i x :=
      tsum_le_tsum fun i => setLIntegral_le_lintegral _ _
    _ = ∑' i, ∑' j, ∑' p, w j * volume {u | FluxShiftHit L R T p i j u} := by
      refine tsum_congr fun i => ?_
      change (∫⁻ x, ∑' j, ∑' p, F i j p x) = _
      rw [lintegral_tsum (fun j => (Measurable.tsum (hm i j)).aemeasurable)]
      refine tsum_congr fun j => ?_
      rw [lintegral_tsum (fun p => (hm i j p).aemeasurable)]
      exact tsum_congr fun p => lintegral_indicator_const (flux_shift_hit_measurable L R T p i j) _
    _ ≤ _ := by
      rw [tsum_comm,← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j => ?_
      simp only [ENNReal.tsum_mul_left]
      rw [mul_comm (w j)]
      exact mul_le_mul_left (flux_shift_hit_length h₂ T j) _

end RemovableSingularityLean.IntrinsicFlux
