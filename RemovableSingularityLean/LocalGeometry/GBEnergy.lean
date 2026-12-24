/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergyField
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Planar Hessian estimate on an interior disk

§2. No derivative of the coefficients or third derivative
of the solution is required for this step.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem graphbound_gradient_at {v : Plane → ℝ} {y : Plane} (hv : ContDiffAt ℝ 2 v y)
    (w : Plane) :
    ContDiffAt ℝ 1 (fun z => fderiv ℝ v z w) y ∧
    ∀ u, fderiv ℝ (fun z => fderiv ℝ v z w) y u = fderiv ℝ (fderiv ℝ v) y u w := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ v) y := hv.fderiv_right (by decide)
  refine ⟨hc.clm_apply contDiffAt_const, fun u => ?_⟩
  have h := (hc.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) w y)
  rw [h.fderiv]
  simp

/-- Uniform interior L¹ control of the planar Hessian on the scale at
which the gradient is O(s) and the elliptic contraction is O(1). -/
theorem graphbound_energy {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : Plane) (s : ℝ), 0 < s →
    ∀ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (v : Plane → ℝ),
      (∀ y ∈ ball x (2*s), ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball x (2*s), ‖fderiv ℝ v y‖ ≤ K*s) →
      (∀ y ∈ ball x (2*s), ∀ i j, |A y i j| ≤ K) →
      (∀ y ∈ ball x (2*s), ∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * w i * w j) →
      (∀ y ∈ ball x (2*s), |∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ v) y (e i) (e j)| ≤ K) →
      ∀ i j, (∫ y in ball x s, |fderiv ℝ (fderiv ℝ v) y (e i) (e j)|) ≤ M*s^2 := by
  obtain ⟨M, hM, h⟩ := graphbound_field_energy hν hK
  refine ⟨M, hM, ?_⟩
  intro x s hs A v hv hd ha hell he i j
  let G := fun j y => fderiv ℝ v y (e j)
  have hc := fun y hy j => graphbound_gradient_at (hv y hy) (e j)
  have hg (y) (hy : y ∈ ball x (2*s)) (j) : |G j y| ≤ K*s := by
    simpa only [Real.norm_eq_abs, (e).orthonormal.1 j, mul_one]
      using (fderiv ℝ v y).le_of_opNorm_le (hd y hy) (e j)
  have ht (y) (hy : y ∈ ball x (2*s)) :
      |∑ i, ∑ j, A y i j * fderiv ℝ (G j) y (e i)| ≤ K := by
    simpa only [G, (hc y hy _).2] using he y hy
  have hk (y) (hy : y ∈ ball x (2*s)) :
      |fderiv ℝ (G 0) y (e 1) - fderiv ℝ (G 1) y (e 0)| ≤ K := by
    simp only [G, (hc y hy 0).2, (hc y hy 1).2,
      (hv y hy).isSymmSndFDerivAt (by norm_num) (e 1) (e 0), sub_self, abs_zero]
    exact hK.le
  refine le_trans (le_of_eq ?_) (h x s hs A G (fun y hy j => (hc y hy j).1) hg ha hell ht hk i j)
  refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
  have hy' := ball_subset_ball (show s ≤ 2*s by linarith) hy
  simp only [G, (hc y hy' j).2]

end RemovableSingularityLean.LocalGeometry
