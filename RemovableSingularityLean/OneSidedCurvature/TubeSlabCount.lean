/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBallArea
import RemovableSingularityLean.RemovalCriteria.WhiteDilationGraph
import Mathlib.Tactic.NormNum

/-!
# Counting disjoint patches by projected area

Each compact patch covers a disk under a one-Lipschitz projection.
Translate the projection to center that disk at zero and use the area
of the unit disk to bound the number of disjoint patches.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem tube_slab_count : ∃ c : ℝ, 0 < c ∧
    ∀ {P : E3 → Plane} {A V : Set E3} {r : ℝ} {K : E3 → Set E3},
      LipschitzWith 1 P → 0 < r →
      (∀ x ∈ A, IsCompact (K x) ∧ K x ⊆ V ∧ ∃ z, ball z r ⊆ P '' K x) →
      A.PairwiseDisjoint K → ∀ B : Finset E3, (↑B : Set E3) ⊆ A →
      B.card * E (c * r ^ 2) ≤ μ V := by
  let c := (surfaceMeasure Plane).real (ball 0 1)
  have hc : 0 < c := white_disk_area_pos zero_lt_one
  refine ⟨c, hc, ?_⟩
  intro P A V r K hP hr hK hd B hB
  have harea (x : E3) (hx : x ∈ B) : E (c * r ^ 2) ≤ μ (K x) := by
    obtain ⟨z, hz⟩ := (hK x (hB hx)).2.2
    let Q := fun y => P y - z
    have hQ : LipschitzWith 1 Q := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      simpa only [Q, dist_sub_right] using hP.dist_le_mul a b
    have hsub : ball (0 : Plane) (1 * r) ⊆ Q '' K x := by
      rw [one_mul]
      intro a ha
      have haz : a + z ∈ ball z r := by simpa only [mem_ball, dist_add_self_left,
        dist_zero_right] using ha
      obtain ⟨y, hy, he⟩ := hz haz
      exact ⟨y, hy, by rw [show Q y = P y - z from rfl, he, add_sub_cancel_right]⟩
    calc
      E (c * r ^ 2) ≤ surfaceMeasure Plane (ball 0 (1 * r)) := by
        rw [tube_ball_dilation hr, ENNReal.ofReal_mul hc.le, mul_comm]
        exact mul_le_mul_right ENNReal.ofReal_toReal_le _
      _ ≤ μ (K x) := by
        rw [surfaceMeasure, surfaceMeasure, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        refine mul_le_mul_right ((measure_mono hsub).trans ?_) _
        simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
          hQ.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) (K x)
  have hdB : (↑B : Set E3).PairwiseDisjoint K := Set.Pairwise.mono hB hd
  calc
    B.card * E (c * r ^ 2) = ∑ _x ∈ B, E (c * r ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ B, μ (K x) := Finset.sum_le_sum harea
    _ = μ (⋃ x ∈ B, K x) :=
      (measure_biUnion_finset hdB fun x hx => (hK x (hB hx)).1.measurableSet).symm
    _ ≤ μ V := measure_mono (iUnion₂_subset fun x hx => (hK x (hB hx)).2.1)

end RemovableSingularityLean.OneSidedCurvature
