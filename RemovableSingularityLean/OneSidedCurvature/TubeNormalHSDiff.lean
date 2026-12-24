/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing shape operator norms by columns

§6. Regard the three columns as a vector in
the Euclidean product of three copies of the ambient space.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem tube_normal_hs_diff {A B : E3 →L[ℝ] E3} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j : Fin 3, ‖A (b₃ j) - B (b₃ j)‖ ≤ δ) :
    Real.sqrt (∑ j : Fin 3, ‖A (b₃ j)‖ ^ 2) ≤
      Real.sqrt (∑ j : Fin 3, ‖B (b₃ j)‖ ^ 2) + 2 * δ := by
  let a : PiLp 2 (fun _ : Fin 3 => E3) := WithLp.toLp 2 fun j => A (b₃ j)
  let b : PiLp 2 (fun _ : Fin 3 => E3) := WithLp.toLp 2 fun j => B (b₃ j)
  have hd : ‖a - b‖ ≤ 2 * δ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    have hj (j : Fin 3) : ‖(a - b) j‖ ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h j) 2
    refine (Finset.sum_le_sum (fun j _ => hj j)).trans ?_
    rw [Fin.sum_univ_three]
    nlinarith only [sq_nonneg δ]
  have hdiff := (norm_sub_norm_le a b).trans hd
  rw [PiLp.norm_eq_of_L2 a,PiLp.norm_eq_of_L2 b] at hdiff
  exact sub_le_iff_le_add'.mp hdiff

end RemovableSingularityLean.OneSidedCurvature
