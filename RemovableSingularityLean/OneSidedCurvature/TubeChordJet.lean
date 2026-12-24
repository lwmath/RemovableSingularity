/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
public import RemovableSingularityLean.OneSidedCurvature.TubeTaylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.NormNum

/-!
# Comparing joint derivatives along the normal chord

§4. §4. The segment in the base variable stays in the half ball. The chord
of the two aligned normals stays in the half annulus, where the second
and third derivatives control the differences of the two lower jets.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric
open scoped RealInnerProductSpace

local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1/2)
local notation "D" => fderiv ℝ

theorem tube_chord_jet {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ x ∈ B, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hjet : tubeChordBounds F L) {x y n N : E3} (hx : x ∈ K) (hy : y ∈ K)
    (hn : ‖n‖ = 1) (hN : ‖N‖ = 1) (hann : 0 ≤ ⟪n,N⟫) :
    let J := Function.uncurry F
    ‖(n,D J (x,n),D (D J) (x,n)) - (N,D J (y,N),D (D J) (y,N))‖ ≤
      max 1 L * (‖x - y‖ + ‖n - N‖) := by
  intro J
  let T := segment ℝ (x,n) (y,N)
  have hc : Convex ℝ T := convex_segment _ _
  have hm (z) (hz : z ∈ T) : z.1 ∈ K ∧ ‖z.2‖ ∈ Icc (1/2 : ℝ) 1 := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
    exact ⟨convex_closedBall _ _ hx hy ha hb hab,
      tube_chord hn hN hann ⟨a,b,ha,hb,hab,rfl⟩⟩
  have hd (z) (hz : z ∈ T) : ContDiffAt ℝ 2 (D J) z := by
    obtain ⟨hp,hq⟩ := hm z hz
    have hu : K ⊆ B := closedBall_subset_ball (by norm_num)
    have hne : z.2 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le hq.1)
    exact (hf _ (hu hp) _ hne).fderiv_right (m := 2) le_rfl
  have hb (z) (hz : z ∈ T) := (hjet _ (hm z hz).1 _ (hm z hz).2).2
  have h₁ := hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := D J)
    (fun z hz => (hd z hz).differentiableAt (by decide)) (fun z hz => (hb z hz).1)
    (right_mem_segment ℝ (x,n) (y,N)) (left_mem_segment ℝ (x,n) (y,N))
  have h₂ : ‖D (D J) (x,n) - D (D J) (y,N)‖ ≤ L * ‖(x,n) - (y,N)‖ := by
    refine hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := D (D J))
      (fun z hz => ((hd z hz).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero) ?_
      (right_mem_segment ℝ (x,n) (y,N)) (left_mem_segment ℝ (x,n) (y,N))
    intro z hz
    have h := (hb z hz).2
    rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one] at h
    exact h
  have hdist : ‖(x,n) - (y,N)‖ ≤ ‖x - y‖ + ‖n - N‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have ht := (mul_le_mul_of_nonneg_left hdist hL.le).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 L) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le ((le_add_of_nonneg_left (norm_nonneg _)).trans
    (le_mul_of_one_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_left 1 L)))
    (max_le (h₁.trans ht) (h₂.trans ht))

end RemovableSingularityLean.OneSidedCurvature
