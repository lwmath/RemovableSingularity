/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalBall
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic.Linarith

/-!
# Measurability of the curvature supremum on a fan

§5. A strict lower bound on the supremum is witnessed
by a point of the open intrinsic ball. The same point stays in the ball
when the center and the radius vary slightly along the fan.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature MeasureTheory

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_star_measurable {S : Set E3} {s : E3 → ℝ} {a d : ℝ} {X : Q → E3} {J : Set Q}
    (hs : embedded_surface S) (hd : 0 < d) (ha : a ∈ Ioc 0 (1 / 4))
    (hm : MeasurableSet J) (hc : ContinuousOn X J) (hi : MapsTo X J S)
    (hr : ContinuousOn (fun q => s (X q)) J)
    (hb : ∀ q ∈ J, 0 < s (X q) ∧ s (X q) ≤ 5 / 4 * R S d (X q)) :
    AEMeasurable (fun q => fluxCurvatureStar S s a (X q)) (volume.restrict J) := by
  let B := fun q => {y ∈ S | D S (X q) y < E (a * s (X q))}
  have hbound (q) (hq : q ∈ J) : BddAbove (gapBaseCurvature S '' B q) := by
    obtain ⟨hl, hu⟩ := hb q hq
    have hhalf : a * s (X q) ≤ R S d (X q) / 2 :=
      (mul_le_mul ha.2 hu hl.le (by norm_num)).trans
        (by linarith only [cappedRadius_pos hs hd (hi hq)])
    refine ⟨2 / R S d (X q), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact gapBaseCurvature_le_of_intrinsicEDist_le_half hs hd (hi hq) hy.1
      (hy.2.le.trans (ENNReal.ofReal_le_ofReal hhalf))
  have hrad : ContinuousOn (fun q => E (a * s (X q))) J :=
    ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hr)
  have hlsc : LowerSemicontinuousOn (fun q => fluxCurvatureStar S s a (X q)) J := by
    intro q hq c hlt
    have hmem : X q ∈ B q :=
      ⟨hi hq, (intrinsicEDist_self (hi hq)).trans_lt (ENNReal.ofReal_pos.mpr
        (mul_pos ha.1 (hb q hq).1))⟩
    have hne : (gapBaseCurvature S '' B q).Nonempty := ⟨_, X q, hmem, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hcy⟩ := exists_lt_of_lt_csSup hne hlt
    have hy' := (intrinsicEDist_comm S y (X q)).trans_lt hy.2
    have hdist := (mass_distance_continuous hs y).comp hc hi q hq
    filter_upwards [self_mem_nhdsWithin, hdist.eventually_lt (hrad q hq) hy'] with r hrJ hr'
    have hmem' : y ∈ B r := ⟨hy.1, (intrinsicEDist_comm S (X r) y).trans_lt hr'⟩
    exact hcy.trans_le (le_csSup (hbound r hrJ) (mem_image_of_mem _ hmem'))
  exact aemeasurable_restrict_of_measurable_subtype hm
    (lowerSemicontinuous_restrict_iff.mpr hlsc).measurable

end RemovableSingularityLean.IntrinsicFlux
