/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBMoment
public import RemovableSingularityLean.LocalGeometry.GBCoarseInterior
public import RemovableSingularityLean.LocalGeometry.GBEnergyBMO
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Interior moments for planar elliptic equations

§2. On an intermediate disk the coarse estimate
controls the full first moment, and the localized affine remainders
control mean oscillation. The same gradient second-difference bound
used for the Hölder estimate suffices here.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem graphbound_moment_of_zygmund {r R ν K M d : ℝ} (hr : 0 < r) (hrR : r < R)
    (hν : 0 < ν) (hK : 0 < K) (hM : 0 ≤ M) (hd : 0 < d) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (v : Plane → ℝ),
      (∀ y ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball (0 : Plane) R, ‖fderiv ℝ v y‖ ≤ K) →
      (∀ y ∈ ball (0 : Plane) R, ∀ i j, |A y i j| ≤ K) →
      (∀ y ∈ ball (0 : Plane) R, ∀ w : Plane,
        ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * w i * w j) →
      (∀ y ∈ ball (0 : Plane) R,
        |∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ v) y (e i) (e j)| ≤ K) →
      (∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R, ∀ i j,
        |A x i j - A y i j| ≤ K * dist x y) →
      (∀ i, ∀ x ∈ ball (0 : Plane) R, ∀ h : Plane, ‖h‖ ≤ d →
        |fderiv ℝ v (x + h) (e i) + fderiv ℝ v (x - h) (e i) - 2 * fderiv ℝ v x (e i)| ≤
          M * ‖h‖) →
      ∀ i j, (∫ y in ball 0 r, |fderiv ℝ (fderiv ℝ v) y (e i) (e j)| ^ n) ≤ C := by
  obtain ⟨ρ, hρ, hρR⟩ := exists_between hrR
  obtain ⟨L, hL, hcoarse⟩ := graphbound_coarse_interior (hr.trans hρ) hρR hν hK
  obtain ⟨B, δ, _, hδ, hbmo⟩ := graphbound_bmo hν hK hM hd (hr.trans hρ) hρR
  obtain ⟨C, hC, hmoment⟩ :=
    graph_moment_bound hr hρ hδ (hL.trans (le_max_left L B)) n
  refine ⟨C, hC, ?_⟩
  intro A v hv hv' ha hell he hl hz i j
  let f := fun y => fderiv ℝ (fderiv ℝ v) y (e i) (e j)
  have hc : ContinuousOn f (closedBall 0 ρ) := by
    intro y hy
    have h := hv y (closedBall_subset_ball hρR hy)
    have h' := (h.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)
    exact ((h'.continuousAt.clm_apply continuousAt_const).clm_apply
      continuousAt_const).continuousWithinAt
  refine hmoment f (hc.mono ball_subset_closedBall)
    ((hcoarse A v hv hv' ha hell he hl i j).trans (le_max_left _ _))
    ((hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall) ?_
  intro x hx s hs hs' _
  obtain ⟨a, ha'⟩ := hbmo A v hv hv' ha hell he hl hz i j x hx s hs hs'
  exact ⟨a, ha'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

end RemovableSingularityLean.LocalGeometry
