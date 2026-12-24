/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergy
import RemovableSingularityLean.LocalGeometry.GBEnergyAffine
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# Subtracting affine functions from the components of the gradient

§2. On a double disk compare each component to its
symmetric secants. No regularity of the gradient beyond C¹ is used.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A common residual field and matrix of slopes on the double disk. -/
theorem graphbound_residual {x : Plane} {s M K : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    {v : Plane → ℝ} (hv : ∀ y ∈ ball x (4*s), ContDiffAt ℝ 2 v y)
    (hd : ∀ y ∈ ball x (4*s), ‖fderiv ℝ v y‖ ≤ K)
    (hz : ∀ i, ∀ y ∈ closedBall x (2*s), ∀ h : Plane, ‖h‖ ≤ 2*s →
      |fderiv ℝ v (y+h) (e i) + fderiv ℝ v (y-h) (e i) - 2*fderiv ℝ v y (e i)| ≤ M * ‖h‖) :
    ∃ (F : Fin 2 → Plane → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ y ∈ ball x (4*s), ∀ j, ContDiffAt ℝ 1 (F j) y) ∧
      (∀ y ∈ ball x (2*s), ∀ j, |F j y| ≤ (12*M)*s) ∧
      (∀ i j, |Q i j| * (2*s) ≤ K) ∧
      (∀ y ∈ ball x (4*s), ∀ i j, fderiv ℝ (F j) y (e i) =
        fderiv ℝ (fderiv ℝ v) y (e i) (e j) - Q i j) := by
  let G := fun j y => fderiv ℝ v y (e j)
  have hc := fun y hy j => graphbound_gradient_at (hv y hy) (e j)
  have hsub : closedBall x (2*s) ⊆ ball x (4*s) := closedBall_subset_ball (by linarith)
  have hgb (j) (y) (hy : y ∈ closedBall x (2*s)) : |G j y| ≤ K := by
    simpa only [Real.norm_eq_abs, (e).orthonormal.1 j, mul_one]
      using (fderiv ℝ v y).le_of_opNorm_le (hd y (hsub hy)) (e j)
  choose L hb ha using fun j => graphbound_affine (by linarith : 0 < 2*s) hM
    (fun y hy => (hc y (hsub hy) j).1.continuousAt) (hgb j) (hz j)
  let F := fun j y => G j y - G j x - L j (y-x)
  let Q := Matrix.of fun i j => L j (e i)
  refine ⟨F,Q,?_,?_,fun i j => hb j i,?_⟩
  · intro y hy j
    exact ((hc y hy j).1.sub contDiffAt_const).sub
      ((L j).contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const))
  · intro y hy j
    exact (ha j y (ball_subset_closedBall hy)).trans_eq (by ring)
  · intro y hy i j
    have hg : DifferentiableAt ℝ (G j) y := (hc y hy j).1.differentiableAt one_ne_zero
    have hl : DifferentiableAt ℝ (fun z => L j (z-x)) y :=
      (L j).differentiableAt.comp y (differentiableAt_id.sub_const _)
    change fderiv ℝ (fun z => (G j z - G j x) - L j (z-x)) y (e i) = _
    rw [fderiv_fun_sub (hg.sub_const _) hl, fderiv_sub_const]
    rw [sub_apply]
    simp only [G, (hc y hy j).2, sub_eq_add_neg,
      fderiv_comp_add_right, ContinuousLinearMap.fderiv, Q, Matrix.of_apply]

end RemovableSingularityLean.LocalGeometry
