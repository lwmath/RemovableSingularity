/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFromStability
import RemovableSingularityLean.OneSidedCurvature.HigherAbsorb
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combine the three terms of the weighted estimate

§4. Split off the continuous curvature density.
The sign choice in the defect at a tie need not vary continuously.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal

theorem weight_combine {S K : Set E3} {H f D : E3 → ℝ} {p η : ℝ} (hs : embedded_surface S)
    (hk : IsCompact K) (hH : ∀ x ∈ S, 0 < H x) (hc : ContinuousOn H S)
    (hη : 0 < η) :
    let μ := surfaceMeasure E3
    let s := 2 + η
    let κ := gapBaseCurvature S
    (∫⁻ x in S ∩ K, E (H x ^ (-p) *
      ((f x / H x) ^ s + κ x ^ s + H x ^ (-η) * D x ^ 2)) ∂μ) ≤
      (∫⁻ x in S ∩ K, E (H x ^ (-p) * (f x / H x) ^ s + H x ^ (-(p + η)) * D x ^ 2) ∂μ) +
      (∫⁻ x in S ∩ K, E (H x ^ (-p) * κ x ^ s) ∂μ) := by
  intro μ s κ
  have hm := (measurableSet_gap_surface hs).inter hk.measurableSet
  have hg : ContinuousOn (fun x => H x ^ (-p) * κ x ^ s) S :=
    (hc.rpow_const (fun x hx => Or.inl (hH x hx).ne')).mul
      ((continuousOn_gapBaseCurvature hs).rpow_const
        (fun _ _ => Or.inr (add_pos zero_lt_two hη).le))
  have hb (x) (hx : x ∈ S ∩ K) :
      1 * (H x ^ (-p) * ((f x / H x) ^ s + κ x ^ s + H x ^ (-η) * D x ^ 2)) ≤
        1 * (H x ^ (-p) * (f x / H x) ^ s + H x ^ (-(p + η)) * D x ^ 2) +
        1 * (H x ^ (-p) * κ x ^ s) := by
    rw [neg_add,Real.rpow_add (hH x hx.1)]
    exact le_of_eq (by ring)
  simpa only [ENNReal.ofReal_one,one_mul] using
    higher_lintegral_split hm zero_le_one zero_le_one zero_le_one
      ((hg.mono inter_subset_left).aemeasurable (μ := μ) hm) hb

end RemovableSingularityLean.OneSidedCurvature
