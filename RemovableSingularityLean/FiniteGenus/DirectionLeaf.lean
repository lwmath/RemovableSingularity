/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.LevelLeaves
public import RemovableSingularityLean.RemovalCriteria.SlideDisks
import Mathlib.Tactic.Linarith

/-!
# The level leaf of a comparison disk

The projected height is constant along the normal lines. Its defining
function agrees with that of the comparison graph, so the equation holds
at the point on the graph above each projected base point.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Set Metric RemovalCriteria
open scoped RealInnerProductSpace

/-- Recover vertical invariance, spatial regularity and the graph equation at a fixed label. -/
theorem direction_leaf {F : E3 → E3 → ℝ} {d : ℝ} {V : (E3 × E3) × ℝ → ℝ}
    {n : E3} {v : ℝ → E3 → ℝ} (hn : ‖n‖ = 1) (hv : comparisonDisks F n v d)
    (he : ∀ (x : E3) (t : ℝ), V ((x, n), t) = v t (diskBase n x))
    (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    (∀ y : E3, ∀ c : ℝ, V ((y + c • n, n), s) = V ((y, n), s)) ∧
    ∀ x ∈ ball (0 : E3) (1 / 4), ContDiffAt ℝ 2 (fun z => V ((z, n), s)) x ∧
      graphEquationAt F (diskLeaf V n s) n (leafPoint (diskLeaf V n s) n x) := by
  constructor
  · intro y c
    have h : y + c • n = diskBase n y + (⟪n, y⟫ + c) • n := by
      rw [diskBase, add_smul, ← add_assoc, sub_add_cancel]
    rw [he, he, h, diskBase_graph hn (diskBase_orthogonal hn y)]
  · intro x hx
    have hb : ‖diskBase n x‖ < 1 := by
      have hh := abs_real_inner_le_norm n x
      rw [hn, one_mul] at hh
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
      linarith only [hh, mem_ball_zero_iff.mp hx]
    obtain ⟨hc, _, _, hgraph⟩ := hv.2.2.2 s hs _ (diskBase_orthogonal hn x) hb
    constructor
    · let P := ContinuousLinearMap.id ℝ E3 - (innerSL ℝ n).smulRight n
      have hV : (fun z => V ((z, n), s)) = v s ∘ P := funext fun z => he z s
      rw [hV]
      exact hc.comp x P.contDiff.contDiffAt
    · have hD : diskLeaf V n s = RemovalCriteria.graphHeight n (v s) := by
        funext z
        rw [diskLeaf, he]
        rfl
      rw [hD, leafPoint_graphHeight]
      exact hgraph

end RemovableSingularityLean.FiniteGenus
