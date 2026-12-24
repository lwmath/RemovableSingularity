/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallHarnack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Harnack comparison on a fixed interior disk

§2 and §6. Divide each radius into 128 equal steps.
The disks with four times the comparison radius stay inside the
domain of the flux inequalities.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_fixed_chain (hN : planarFluxHarnack) {l K : ℝ} (hl : 0 < l) (hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Plane → ℝ) (X : Plane → Plane →L[ℝ] ℝ),
      (∀ y ∈ ball 0 (27 / 32), 0 < g y ∧ ContDiffAt ℝ 1 g y ∧ ContDiffAt ℝ 1 X y ∧
        ‖X y‖ ≤ K * (|g y| + ‖gradient g y‖) ∧
        l * ‖gradient g y‖ ^ 2 ≤ X y (gradient g y) + K * |g y| * ‖gradient g y‖ ∧
        |wallDiv X y| ≤ K * (|g y| + ‖gradient g y‖)) →
      ∀ y ∈ ball 0 (4 / 5), g y ≤ C * g 0 ∧ g 0 ≤ C * g y := by
  obtain ⟨C,hC,hcomp⟩ := hN l K hl hK
  refine ⟨C ^ 128,one_le_pow₀ hC,?_⟩
  intro g X h y hy
  rw [mem_ball,dist_zero_right] at hy
  let p := fun k : ℕ => ((k : ℝ) / 128) • y
  have hball (k : ℕ) (hk : k ≤ 128) :
      closedBall (p k) (4 * (1 / 128)) ⊆ ball 0 (27 / 32) := by
    have hk' : (k : ℝ) ≤ 128 := by exact_mod_cast hk
    have hp : ‖p k‖ ≤ ‖y‖ := by
      unfold p
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hk'])
    apply closedBall_subset_ball'
    rw [dist_zero_right]
    linarith only [hp,hy]
  have hstep (k : ℕ) : p (k + 1) ∈ ball (p k) (1 / 128) := by
    rw [mem_ball,dist_eq_norm]
    unfold p
    rw [← sub_smul,Nat.cast_succ,← sub_div,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (by positivity)]
    linarith only [hy]
  have hchain (k : ℕ) (hk : k ≤ 128) :
      g (p k) ≤ C ^ k * g 0 ∧ g 0 ≤ C ^ k * g (p k) := by
    induction k with
    | zero => simp [p]
    | succ k ih =>
      have hk' := (Nat.le_succ k).trans hk
      obtain ⟨h₁,h₂⟩ := ih hk'
      obtain ⟨h₃,h₄⟩ := hcomp (p k) (1 / 128) g X (by norm_num)
        (fun z hz => h z (hball k hk' hz)) _ (hstep k)
      have hC' : 0 ≤ C := zero_le_one.trans hC
      constructor
      · rw [pow_succ',mul_assoc]
        exact h₃.trans (mul_le_mul_of_nonneg_left h₁ hC')
      rw [pow_succ,mul_assoc]
      exact h₂.trans (mul_le_mul_of_nonneg_left h₄ (pow_nonneg hC' _))
  have hend : p 128 = y := by norm_num [p]
  simpa only [hend] using hchain 128 le_rfl

end RemovableSingularityLean.OneSidedCurvature
