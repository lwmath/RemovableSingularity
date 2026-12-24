/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Intrinsic length of a lifted planar segment

On a convex domain a section with differential bounded by two lifts
straight segments to paths of at most twice their Euclidean length.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set
open scoped ENNReal NNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_slab_length {S : Set E3} {D : Set Plane} {u : Plane → E3}
    (hc : Convex ℝ D) (hm : MapsTo u D S)
    (hu : ∀ a ∈ D, ContDiffAt ℝ 2 u a ∧ ‖fderiv ℝ u a‖ ≤ 2)
    {y z : Plane} (hy : y ∈ D) (hz : z ∈ D) :
    intrinsicEDist S (u y) (u z) ≤ ENNReal.ofReal (2 * dist y z) := by
  have hl : LipschitzOnWith 2 u D := by
    refine hc.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun a ha => (hu a ha).1.differentiableAt (by decide)) ?_
    intro a ha
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat]
    exact (hu a ha).2
  have hline := hc.mapsTo_lineMap hy hz
  have hlip := hl.comp (lipschitzWith_lineMap (𝕜 := ℝ) y z).lipschitzOnWith hline
  simpa only [Function.comp_apply, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    NNReal.coe_mul, NNReal.coe_ofNat, coe_nndist, mul_one] using
    intrinsicEDist_le_of_lipschitzOnWith zero_le_one (hm.comp hline) hlip

end RemovableSingularityLean.OneSidedCurvature
