/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHitCostBound
public import RemovableSingularityLean.IntrinsicFlux.FluxHitTurn
import Mathlib.Tactic.Ring

/-!
# The crossing error after normalizing by radius

§5. Reserve the gradient error before integrating
in level coordinates. Only one inverse radius remains outside
the crossing count.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_hit_scaled {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop} {T : ℝ}
    {i : ι} {x : ℝ} {a D₀ r : ℝ≥0∞} {w y W : ι → ℝ≥0∞}
    (hr : r ≠ 0) (hr' : r ≠ ⊤)
    (h : ∀ j p, FluxShiftHit L R T p i j x → a ≤ y j + D₀)
    (hw : ∀ j, y j ^ 2 * w j = r * W j) :
    (a * min 1 (fluxShiftCost L R T w i x) / r)^2 - 2 * (D₀ / r)^2 ≤
      2 * (fluxShiftCost L R T W i x / r) := by
  have he : fluxShiftCost L R T (fun j => y j ^ 2 * w j) i x =
      r * fluxShiftCost L R T W i x := by
    unfold fluxShiftCost
    simp only [hw,← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => tsum_congr fun p => ?_
    exact indicator_const_mul _ (fun _ => W j) r x
  have hf := flux_hit_cost_bound (w := w) h
  rw [he] at hf
  rw [tsub_le_iff_right]
  simp only [div_eq_mul_inv,mul_pow]
  refine (mul_le_mul_left hf (r⁻¹ ^ 2)).trans_eq ?_
  have hi := ENNReal.mul_inv_cancel hr hr'
  calc
    _ = 2 * (fluxShiftCost L R T W i x * r⁻¹) * (r*r⁻¹) + 2 * (D₀^2 * (r⁻¹)^2) := by ring
    _ = _ := by rw [hi,mul_one]

end RemovableSingularityLean.IntrinsicFlux
