/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergyDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform small-scale Hessian oscillation on interior disks

§2. On each smaller concentric disk the available scales
depend only on the radii and the scale of the gradient estimate.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Interior bound on the mean oscillation of each Hessian component.
The center for the oscillation can depend on the ball and entry. -/
theorem graphbound_bmo {ν K M d r R : ℝ} (hν : 0 < ν) (hK : 0 < K) (hM : 0 ≤ M)
    (hd : 0 < d) (hr : 0 < r) (hrR : r < R) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (v : Plane → ℝ),
      (∀ y ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball 0 R, ‖fderiv ℝ v y‖ ≤ K) →
      (∀ y ∈ ball 0 R, ∀ i j, |A y i j| ≤ K) →
      (∀ y ∈ ball 0 R, ∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * w i * w j) →
      (∀ y ∈ ball 0 R, |∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ v) y (e i) (e j)| ≤ K) →
      (∀ x ∈ ball 0 R, ∀ y ∈ ball 0 R, ∀ i j, |A x i j - A y i j| ≤ K * dist x y) →
      (∀ i, ∀ x ∈ ball 0 R, ∀ h : Plane, ‖h‖ ≤ d →
        |fderiv ℝ v (x+h) (e i) + fderiv ℝ v (x-h) (e i) - 2*fderiv ℝ v x (e i)| ≤ M * ‖h‖) →
      ∀ i j, ∀ x ∈ ball (0 : Plane) r, ∀ s : ℝ, 0 < s → s ≤ δ →
        ∃ a : ℝ, (∫ y in ball x s, |fderiv ℝ (fderiv ℝ v) y (e i) (e j) - a|) ≤ C*s^2 := by
  obtain ⟨C,hC,h⟩ := graphbound_bmo_disk hν hK hM
  have hp := sub_pos.mpr hrR
  refine ⟨C, min (min (d/2) (1/2)) (min (r/4) ((R-r)/4)), hC, by positivity, ?_⟩
  intro A v hv hg ha hell he hl hz i j x hx s hs hs'
  simp only [le_min_iff] at hs'
  have hsub : ball x (4*s) ⊆ ball (0 : Plane) R := by
    intro y hy
    rw [mem_ball] at hx hy ⊢
    linarith [dist_triangle y x 0, hs'.2.2]
  have hsub' : closedBall x (2*s) ⊆ ball (0 : Plane) R :=
    (closedBall_subset_ball (by linarith : 2*s < 4*s)).trans hsub
  obtain ⟨Q,hQ⟩ := h x s hs (by linarith [hs'.1.2]) A v
    (fun y hy => hv y (hsub hy)) (fun y hy => hg y (hsub hy))
    (fun y hy => ha y (hsub hy)) (fun y hy => hell y (hsub hy))
    (fun y hy => he y (hsub hy))
    (fun y hy => hl x (ball_subset_ball hrR.le hx) y (hsub hy))
    (fun i y hy u hu => hz i y (hsub' hy) u (by linarith [hs'.1.1]))
  exact ⟨Q i j, hQ i j⟩

end RemovableSingularityLean.LocalGeometry
