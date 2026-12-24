/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergyResidual
import RemovableSingularityLean.LocalGeometry.GBEnergySlopes
import RemovableSingularityLean.LocalGeometry.GBCoarse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hessian mean oscillation from the Zygmund bound on the gradient

§2. On a given disk first bound the integrated elliptic
contraction frozen at the center. This controls the slopes of an affine
approximation to the gradient in the two combinations where boundedness
is needed. Apply the localized planar integral estimate to the residual.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Uniform oscillation bound for all four Hessian entries about a
single matrix, valid on the disk of one quarter the input radius. -/
theorem graphbound_bmo_disk {ν K M : ℝ} (hν : 0 < ν) (hK : 0 < K) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Plane) (s : ℝ), 0 < s → 2*s ≤ 1 →
    ∀ (A : Plane → Mat) (v : Plane → ℝ),
      (∀ y ∈ ball x (4*s), ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball x (4*s), ‖fderiv ℝ v y‖ ≤ K) →
      (∀ y ∈ ball x (4*s), ∀ i j, |A y i j| ≤ K) →
      (∀ y ∈ ball x (4*s), ∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * w i * w j) →
      (∀ y ∈ ball x (4*s), |∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ v) y (e i) (e j)| ≤ K) →
      (∀ y ∈ ball x (4*s), ∀ i j, |A x i j - A y i j| ≤ K * dist x y) →
      (∀ i, ∀ y ∈ closedBall x (2*s), ∀ h : Plane, ‖h‖ ≤ 2*s →
        |fderiv ℝ v (y+h) (e i) + fderiv ℝ v (y-h) (e i) - 2*fderiv ℝ v y (e i)| ≤ M * ‖h‖) →
      ∃ Q : Mat, ∀ i j,
        (∫ y in ball x s, |fderiv ℝ (fderiv ℝ v) y (e i) (e j) - Q i j|) ≤ C*s^2 := by
  obtain ⟨P,hP,hcoarse⟩ := graphbound_coarse hν hK
  obtain ⟨T,hT,htest⟩ := graphbound_slopes hK (by positivity : 0 ≤ 12*M) (by positivity : 0 ≤ 4*P)
  let W := K + T + 4*K*K + 12*M
  have hW : 0 < W := by unfold W; positivity
  have hw : K + (T + 4*K*K) ≤ W := by unfold W; linarith
  have hw' : K ≤ W := by linarith [sq_nonneg K]
  obtain ⟨C,hC,henergy⟩ := graphbound_field_energy hν hW
  refine ⟨C+1, by positivity, ?_⟩
  intro x s hs hs' A v hv hd ha hell he hl hz
  have hsub : ball x (2*s) ⊆ ball x (4*s) := ball_subset_ball (by linarith)
  have hc := hcoarse x (2*s) (by positivity) hs' A v
  rw [show 2*(2*s) = 4*s by ring] at hc
  have hp := (hc hv hd ha hell he hl).2
  rw [show P * (2*s)^2 = (4*P)*s^2 by ring] at hp
  obtain ⟨F,Q,hF,hb,hQ,hq⟩ := graphbound_residual hs hM hv hd hz
  obtain ⟨ht,hk⟩ := htest x s hs (A x) Q v F hv (ha x (mem_ball_self (by positivity))) hF hb hq hp
  have htrace (y) (hy : y ∈ ball x (2*s)) :
      |∑ i, ∑ j, A y i j * fderiv ℝ (F j) y (e i)| ≤ W := by
    have hl' (i j) : |A x i j - A y i j| ≤ K*(2*s) :=
      (hl y (hsub hy) i j).trans (mul_le_mul_of_nonneg_left
        (by rw [dist_comm]; exact (mem_ball.mp hy).le) hK.le)
    have h := graphbound_vary_slopes hK hl' hQ ht
    simp only [hq _ (hsub hy), mul_sub, Finset.sum_sub_distrib]
    exact (abs_sub _ _).trans ((add_le_add (he y (hsub hy)) h).trans hw)
  have hskew (y) (hy : y ∈ ball x (2*s)) :
      |fderiv ℝ (F 0) y (e 1) - fderiv ℝ (F 1) y (e 0)| ≤ W := by
    rw [hq _ (hsub hy), hq _ (hsub hy),
      (hv y (hsub hy)).isSymmSndFDerivAt (by norm_num) (e 1) (e 0),
      sub_sub_sub_cancel_left, abs_sub_comm]
    exact hk.trans (by linarith [sq_nonneg K])
  refine ⟨Q, fun i j => ?_⟩
  have hi := henergy x s hs A F (fun y hy => hF y (hsub hy))
    (fun y hy j => (hb y hy j).trans (mul_le_mul_of_nonneg_right
      (by unfold W; linarith [sq_nonneg K]) hs.le))
    (fun y hy i j => (ha y (hsub hy) i j).trans hw') (fun y hy => hell y (hsub hy))
    htrace hskew i j
  refine le_trans (le_of_eq ?_) (hi.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))
  refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
  rw [hq y (ball_subset_ball (by linarith : s ≤ 4*s) hy)]

end RemovableSingularityLean.LocalGeometry
