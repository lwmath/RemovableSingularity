/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergy
public import RemovableSingularityLean.LocalGeometry.GBCoarseFreeze
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarse L¹ control for the planar difference quotient equation

For §2, apply the gradient energy estimate to the
solution multiplied by the radius. The L¹ control of the Hessian is of
order s while its contraction with the frozen matrix is of order s².
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem graphbound_coarse {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : Plane) (s : ℝ), 0 < s → s ≤ 1 →
    ∀ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (v : Plane → ℝ),
      (∀ y ∈ ball x (2 * s), ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball x (2 * s), ‖fderiv ℝ v y‖ ≤ K) →
      (∀ y ∈ ball x (2 * s), ∀ i j, |A y i j| ≤ K) →
      (∀ y ∈ ball x (2 * s), ∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * w i * w j) →
      (∀ y ∈ ball x (2 * s),
        |∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ v) y (e i) (e j)| ≤ K) →
      (∀ y ∈ ball x (2 * s), ∀ i j, |A x i j - A y i j| ≤ K * dist x y) →
      (∀ i j, (∫ y in ball x s, |fderiv ℝ (fderiv ℝ v) y (e i) (e j)|) ≤ M * s) ∧
      (∫ y in ball x s, |∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ v) y (e i) (e j)|) ≤
        M * s ^ 2 := by
  obtain ⟨L, hL, henergy⟩ := graphbound_energy hν hK
  refine ⟨max L (Real.pi * K + 4 * K * L), hL.trans (le_max_left _ _), ?_⟩
  intro x s hs hs' A v hv hd ha hell he hl
  have hw (y) (hy : y ∈ ball x (2 * s)) : ContDiffAt ℝ 2 (s • v) y :=
    (hv y hy).const_smul s
  have hd' (y) (hy : y ∈ ball x (2 * s)) : ‖fderiv ℝ (s • v) y‖ ≤ K * s := by
    rw [fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      mul_comm K]
    exact mul_le_mul_of_nonneg_left (hd y hy) hs.le
  let H := fun y => Matrix.of fun i j => fderiv ℝ (fderiv ℝ v) y (e i) (e j)
  have hscale : fderiv ℝ (fderiv ℝ (s • v)) = s • fderiv ℝ (fderiv ℝ v) := by
    rw [fderiv_const_smul_field]
    exact fderiv_const_smul_field (f := fderiv ℝ v) s
  have he' (y) (hy : y ∈ ball x (2 * s)) :
      |∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ (s • v)) y (e i) (e j)| ≤ K := by
    calc
      _ = |s * (∑ i, ∑ j, A y i j * H y i j)| := by
        simp only [H, Matrix.of_apply, hscale, Pi.smul_apply,
          smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm s]
      _ ≤ K := by
        rw [abs_mul, abs_of_pos hs]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs').trans (he y hy)
  have hb (i j) : (∫ y in ball x s, |H y i j|) ≤ L * s := by
    apply (mul_le_mul_iff_right₀ hs).mp
    have h := henergy x s hs A (s • v) hw hd' ha hell he' i j
    simp only [hscale, Pi.smul_apply, smul_apply,
      smul_eq_mul, abs_mul, abs_of_pos hs, integral_const_mul] at h
    rw [show s * (L * s) = L * s ^ 2 by ring]
    exact h
  have hc (i j) : ContinuousOn (fun y => H y i j) (closedBall x s) := by
    intro y hy
    have h := hv y (closedBall_subset_ball (by linarith : s < 2 * s) hy)
    have h' := (h.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)
    exact ((h'.continuousAt.clm_apply continuousAt_const).clm_apply
      continuousAt_const).continuousWithinAt
  have hsub : ball x s ⊆ ball x (2 * s) := ball_subset_ball (by linarith)
  refine ⟨fun i j => (hb i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le), ?_⟩
  exact (graphbound_coarse_freeze hK hs hc (fun y hy => he y (hsub hy))
    (fun y hy => hl y (hsub hy)) hb).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end RemovableSingularityLean.LocalGeometry
