/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftHitSum
import RemovableSingularityLean.IntrinsicFlux.FluxHitMinimum
import Mathlib.Algebra.GroupWithZero.Indicator

/-!
# The truncated cost of the crossings of a turn

§5. Use the terminal arc and the entire walk as
the index of a crossing. Each visit then carries its own weight
and the error bound is shared by all visits.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set
open scoped ENNReal

theorem flux_hit_cost_bound {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop} {T : ℝ}
    {i : ι} {x : ℝ} {a D : ℝ≥0∞} {w y : ι → ℝ≥0∞}
    (h : ∀ j p, FluxShiftHit L R T p i j x → a ≤ y j + D) :
    a^2 * (min 1 (fluxShiftCost L R T w i x))^2 ≤
      2 * fluxShiftCost L R T (fun j => y j ^ 2 * w j) i x + 2 * D^2 := by
  let B := fun z : ι × List ι =>
    {u | FluxShiftHit L R T z.2 i z.1 u}.indicator (fun _ => w z.1) x
  have hw : (∑' z, B z) = fluxShiftCost L R T w i x := tsum_prod'
  have hy : (∑' z, y z.1 ^ 2 * B z) = fluxShiftCost L R T (fun j => y j ^ 2 * w j) i x := by
    rw [tsum_prod',fluxShiftCost]
    refine tsum_congr fun j => tsum_congr fun p => ?_
    exact (indicator_const_mul {u | FluxShiftHit L R T p i j u} (fun _ => w j) (y j ^ 2) x).symm
  rw [← hw,← hy]
  refine flux_hit_minimum (b := B) (y := fun z => y z.1) ?_
  exact fun z hz => h z.1 z.2 (mem_of_indicator_ne_zero hz)

end RemovableSingularityLean.IntrinsicFlux
