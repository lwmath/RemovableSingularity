/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphShape
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalDirection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Signed height in the graph normal coordinates

§2 and §6. Express the physical intersection equation
in the horizontal and vertical components of the upward unit normal.
The length parameter is already in graph units.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_fixed_components {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (u : Plane → ℝ) (x : Plane) (t : ℝ) :
    let N := e - i (gradient u x)
    let s := t / ‖N‖
    x + t • graphNormalHorizontal (fderiv ℝ u x) = x - s • gradient u x ∧
      t * graphNormalVertical (fderiv ℝ u x) = s := by
  intro N s
  have hn : Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2) = ‖N‖ := by
    have H : ‖N‖ ^ 2 = 1 + ‖fderiv ℝ u x‖ ^ 2 := by
      unfold N
      rw [norm_sub_sq_real,he,(hi _).mpr ⟨gradient u x,rfl⟩,
        i.norm_map,gradient,(toDual ℝ Plane).symm.norm_map]
      ring
    rw [← H,Real.sqrt_sq (norm_nonneg _)]
  unfold s
  rw [graphNormalHorizontal,graphNormalVertical,hn,div_eq_mul_inv,
    smul_smul,mul_neg,neg_smul,← sub_eq_add_neg,gradient]
  exact ⟨rfl,rfl⟩

end RemovableSingularityLean.OneSidedCurvature
