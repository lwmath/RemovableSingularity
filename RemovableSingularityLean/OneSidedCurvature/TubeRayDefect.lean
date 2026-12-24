/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightDefect
public import RemovableSingularityLean.OneSidedCurvature.WeightReference
import RemovableSingularityLean.OneSidedCurvature.TubeAffShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Curvature bound by the defect along a ray

§4. Apply the triangle inequality to each column of
the extended shapes, with either normal sign. The three reference
columns cost at most six times the squared operator norm.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ

theorem tube_ray_defect {S : Set E3} {A₀ : E3 → E3 →L[ℝ] E3} {N : E3 → E3}
    {L : ℝ} {x : E3} (ha : ‖A₀ x‖ ≤ L) :
    gapBaseCurvature S x ^ 2 ≤ 2 * tubeDefect S N A₀ x ^ 2 + 6 * L ^ 2 := by
  let n := gapBaseNormal S x
  let A := gapTangentialShape S n x
  obtain ⟨σ,hσ,he⟩ : ∃ σ : ℝ, ‖σ‖ = 1 ∧ tubeDefect S N A₀ x = tubeDistance A (A₀ x) σ := by
    rcases tube_choice_cases ⟪n x,N x⟫ (tubeDistance A (A₀ x) 1)
      (tubeDistance A (A₀ x) (-1)) with h|h
    · exact ⟨1,by simp,h.2⟩
    exact ⟨-1,by simp,h.2⟩
  rw [he,tubeDistance,gapBaseCurvature,gapTangentialCurvature,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  calc
    (∑ i, ‖A (b₃ i)‖ ^ 2) ≤ ∑ i, (2 * ‖A (b₃ i) - σ • A₀ x (b₃ i)‖ ^ 2 + 2 * L ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hb : ‖σ • A₀ x (b₃ i)‖ ≤ L := by
        rw [norm_smul,hσ,one_mul]
        exact ((A₀ x).le_opNorm _).trans (by rw [(b₃).norm_eq_one,mul_one]; exact ha)
      have hd := (norm_le_norm_sub_add (A (b₃ i)) _).trans (add_le_add_right hb _)
      refine (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans ?_
      nlinarith only [sq_nonneg (‖A (b₃ i) - σ • A₀ x (b₃ i)‖ - L)]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
      ring

theorem tube_ray_defect_graph {S U : Set E3} {e : E3} {w : E3 → ℝ} {L : ℝ}
    (he : ‖e‖ = 1) (hw : ∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e))
    (hd : ∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1)
    (hm : ∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) {x : E3} (hx : x ∈ U) :
    gapBaseCurvature S x ^ 2 ≤
      2 * tubeDefect S (leafNormal (graphHeight e w)) (tubeReference e w) x ^ 2 + 6 * L ^ 2 :=
  tube_ray_defect (tube_reference_norm he hw hd hm hx)

end RemovableSingularityLean.OneSidedCurvature
