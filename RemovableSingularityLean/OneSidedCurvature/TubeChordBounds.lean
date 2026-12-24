/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.LocalGeometry.LogGapScaling
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum

/-!
# Joint derivative bounds along chords of unit normals

§4. The annular derivative estimate
for homogeneous integrands applies on every chord of aligned unit
normals. For a fixed integrand compactness also gives a bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry
open scoped ContDiff

local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "D" => fderiv ℝ

/-- Common bounds for the first three joint derivatives along the allowed chords. -/
@[expose] def tubeChordBounds (F : E3 → E3 → ℝ) (M : ℝ) : Prop :=
  ∀ x ∈ K, ∀ n : E3, ‖n‖ ∈ Icc (1 / 2 : ℝ) 1 →
    ‖D (Function.uncurry F) (x,n)‖ ≤ M ∧
    ‖D (D (Function.uncurry F)) (x,n)‖ ≤ M ∧
    ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ M

theorem tube_chord_bounds {F : E3 → E3 → ℝ} {L : ℝ}
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hu₃ : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖D (Function.uncurry F) (x,n)‖ ≤ L ∧
      ‖D (D (Function.uncurry F)) (x,n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L) :
    tubeChordBounds F (16 * L) := by
  intro x hx n hn
  have hx' : x ∈ B := closedBall_subset_ball (by norm_num) hx
  refine gap_derivative_bounds_of_homogeneous (G := Function.uncurry F)
    isOpen_ball hx' ?_ hf (hu₃ x hx') hn.1 (hn.2.trans (by norm_num))
  intro y hy z t ht
  change F y (t • z) = t * F y z
  rw [hh y hy, abs_of_pos ht]

/-- For a fixed integrand, compactness alone supplies the bounds. -/
theorem tube_chord_bounds_exists {F : E3 → E3 → ℝ}
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) :
    ∃ M : ℝ, 0 < M ∧ tubeChordBounds F M := by
  let T := K ×ˢ (closedBall (0 : E3) 1 ∩ {v : E3 | (1 / 2 : ℝ) ≤ ‖v‖})
  have ht : IsCompact T := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  have hg (p) (hp : p ∈ T) : ContDiffAt ℝ 3 (Function.uncurry F) p :=
    hf p.1 (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hp.1) p.2
      (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hp.2.2))
  have hc (j : ℕ) (hj : (j : ℕ∞ω) ≤ 3) :
      ContinuousOn (iteratedFDeriv ℝ j (Function.uncurry F)) T :=
    fun p hp => ((hg p hp).continuousAt_iteratedFDeriv hj).continuousWithinAt
  obtain ⟨a, ha⟩ := ht.exists_bound_of_continuousOn (hc 1 (by norm_num))
  obtain ⟨b, hb⟩ := ht.exists_bound_of_continuousOn (hc 2 (by norm_num))
  obtain ⟨c, hc'⟩ := ht.exists_bound_of_continuousOn (hc 3 (by norm_num))
  simp only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at ha hb
  refine ⟨max 1 (max a (max b c)), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx n hn
  have hp : (x,n) ∈ T := ⟨hx, mem_closedBall_zero_iff.mpr hn.2, hn.1⟩
  exact ⟨(ha _ hp).trans (le_max_of_le_right (le_max_left _ _)),
    (hb _ hp).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
    (hc' _ hp).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩

end RemovableSingularityLean.OneSidedCurvature
