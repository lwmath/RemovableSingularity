/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBJetTrace
public import RemovableSingularityLean.LocalGeometry.GBJetLipschitz
import Mathlib.Tactic.Linarith

/-!
# Uniform matrix and trace constants for the rescaled graph equation

§2. The same coefficient bound works throughout
the family with the given unit-normal derivative bounds.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric RemovalCriteria

local notation "B" => ball (0 : E3) 1
local notation "W" => Set.prod (closedBall (0 : E3) (1 / 2))
  (closedBall (0 : E3) 2 ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))

/-- A common size and Lipschitz bound for the vertical Hessian and
the mixed trace, obtained directly from the three unit-normal bounds. -/
theorem graphbound_uniform_coefficients {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hu : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (Function.uncurry F) (x, n)‖ ≤ L ∧
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) :
    let M := 1 + 200 * L
    let P := fun z : E3 × E3 => fderiv ℝ (fderiv ℝ (F z.1)) z.2
    let H := fun z : E3 × E3 => mixedNormalTrace F z.1 z.2
    1 ≤ M ∧ (∀ z ∈ W, ‖P z‖ ≤ M ∧ |H z| ≤ M) ∧
      ∀ z ∈ W, ∀ w ∈ W, ‖P z - P w‖ ≤ M * dist z w ∧ |H z - H w| ≤ M * dist z w := by
  intro M P H
  let J := fderiv ℝ (fderiv ℝ (Function.uncurry F))
  have hc (z) (hz : z ∈ W) : ContDiffAt ℝ 2 (Function.uncurry F) z := by
    have hn : z.2 ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hz.2.2)
    have hx : z.1 ∈ B := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hz.1
    exact (hf z.1 hx z.2 hn).of_le (by decide)
  have hp (z) (hz : z ∈ W) (v w : E3) : P z v w = J z (0, v) (0, w) :=
    chart_vertical_hessian (x := z.1) (n := z.2) (hc z hz) v w
  have ht (z) (hz : z ∈ W) : H z =
      ∑ i, J z (EuclideanSpace.basisFun (Fin 3) ℝ i, 0) (0, EuclideanSpace.basisFun (Fin 3) ℝ i) :=
    graphbound_trace_identity (x := z.1) (n := z.2) (hc z hz)
  obtain ⟨hsize, hlip⟩ := graphbound_joint_lipschitz hL hh hf hu
  refine ⟨by unfold M; linarith, ?_, ?_⟩
  · intro z hz
    obtain ⟨hP, hH⟩ := graphbound_joint_components (hp z hz) (ht z hz)
    have hJ : ‖J z‖ ≤ 16 * L := hsize z hz
    unfold M
    exact ⟨by linarith only [hL, hP, hJ], by linarith only [hL, hH, hJ]⟩
  · intro z hz w hw
    have hdiff (v u : E3) : (P z - P w) v u = (J z - J w) (0, v) (0, u) := by
      simp only [sub_apply, hp z hz, hp w hw]
    obtain ⟨hP, hH⟩ := graphbound_joint_components (c := H z - H w) hdiff (by
      rw [ht z hz, ht w hw, ← Finset.sum_sub_distrib]
      simp only [sub_apply])
    have hJ : ‖J z - J w‖ ≤ 64 * L * dist z w := hlip z hz w hw
    have hD : 3 * (64 * L) * dist z w ≤ M * dist z w :=
      mul_le_mul_of_nonneg_right (by unfold M; linarith only [hL]) dist_nonneg
    exact ⟨by linarith only [hP, hJ, hD, norm_nonneg (J z - J w)],
      by linarith only [hH, hJ, hD]⟩

end RemovableSingularityLean.LocalGeometry
