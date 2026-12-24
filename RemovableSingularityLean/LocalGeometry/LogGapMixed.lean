/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Joint derivative bounds from Euclidean mixed derivatives

For (H2) in the Euclidean chart convention of §2, each slot is
either a position or a normal variation. Multilinearity controls the joint
derivative in the product norm, with at most eight terms through order three.
This step takes the chart derivatives as inputs.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open NormedSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} {M : ℝ}

private theorem gap_mixed_term {F : (W × W) [×k]→L[ℝ] ℝ}
    (hM : 0 ≤ M) (h : ∀ v : Fin k → W × W, (∀ j, ‖v j‖ = 1) →
      (∀ j, (v j).1 = 0 ∨ (v j).2 = 0) → ‖F v‖ ≤ M)
    (u : Fin k → W × W) (hu : ∀ j, (u j).1 = 0 ∨ (u j).2 = 0) :
    ‖F u‖ ≤ M * ∏ j, ‖u j‖ := by
  by_cases hz : ∃ j, u j = 0
  · obtain ⟨j, hj⟩ := hz
    rw [F.map_coord_zero j hj, norm_zero]
    positivity
  push Not at hz
  have hn := h (fun j => normalize (u j)) (fun j => norm_normalize (hz j)) (by
    intro j
    rcases hu j with hj | hj
    · left; simp [normalize, hj]
    · right; simp [normalize, hj])
  have he := F.map_smul_univ (fun j => ‖u j‖) (fun j => normalize (u j))
  simp only [norm_smul_normalize] at he
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

private theorem gap_joint_norm {F : (W × W) [×k]→L[ℝ] ℝ} (hM : 0 ≤ M)
    (h : ∀ v : Fin k → W × W, (∀ j, ‖v j‖ = 1) →
      (∀ j, (v j).1 = 0 ∨ (v j).2 = 0) → ‖F v‖ ≤ M) :
    ‖F‖ ≤ 2 ^ k * M := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro v
  let a := fun j => ((v j).1, (0 : W))
  let b := fun j => ((0 : W), (v j).2)
  have he : F v = ∑ s : Finset (Fin k), F (s.piecewise a b) := by
    rw [← F.map_add_univ]
    congr 1
    ext j <;> simp [a, b]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s : Finset (Fin k), M * ∏ j, ‖v j‖ := by
      refine Finset.sum_le_sum fun s _ => ?_
      refine (gap_mixed_term hM h _ ?_).trans (mul_le_mul_of_nonneg_left ?_ hM)
      · intro j
        by_cases hj : j ∈ s <;> simp [hj, a, b]
      · refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) ?_
        intro j _
        by_cases hj : j ∈ s <;>
          simp [hj, a, b, Prod.norm_def, norm_nonneg]
    _ = _ := by simp [Fintype.card_finset, mul_assoc]

/-- At each unit-normal point, use the same mixed derivative bound for
each choice of unit position and normal slots and each order from 1 to 3. -/
theorem gap_joint_bounds_of_mixed {G : W × W → ℝ} {p : W × W} (hM : 0 ≤ M)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ v : Fin j → W × W, (∀ l, ‖v l‖ = 1) →
      (∀ l, (v l).1 = 0 ∨ (v l).2 = 0) → ‖iteratedFDeriv ℝ j G p v‖ ≤ M) :
    ‖fderiv ℝ G p‖ ≤ 8 * M ∧ ‖fderiv ℝ (fderiv ℝ G) p‖ ≤ 8 * M ∧
    ‖iteratedFDeriv ℝ 3 G p‖ ≤ 8 * M := by
  have H (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) : ‖iteratedFDeriv ℝ j G p‖ ≤ 8 * M := by
    refine (gap_joint_norm hM (h j hj hj')).trans (mul_le_mul_of_nonneg_right ?_ hM)
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj').trans (by norm_num)
  have h₁ := H 1 le_rfl (by decide)
  have h₂ := H 2 (by decide) (by decide)
  rw [norm_iteratedFDeriv_one] at h₁
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h₂
  exact ⟨h₁, h₂, H 3 (by decide) le_rfl⟩

end RemovableSingularityLean.LocalGeometry
