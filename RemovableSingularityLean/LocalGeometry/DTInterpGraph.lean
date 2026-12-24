/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTJetSolution
import RemovableSingularityLean.LocalGeometry.SLGraph
import RemovableSingularityLean.LocalGeometry.SLHessian
import RemovableSingularityLean.LocalGeometry.SLJet
import Mathlib.Tactic.NormNum

/-!
# Uniform jet bounds for interpolation

§2. Retain the uniform pointwise slope and Hessian
bounds together with a half-Hölder seminorm of the Hessian.
All three constants are chosen before the integrand and solution.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

theorem dt_interp_graph {l L : ℝ} (hl : 0 < l) (hL : 0 < L)
    (M : ℝ) {R : ℝ} (hR : 0 < R) (hR' : R < 1) :
    ∃ H : ℝ, 0 < H ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n t i M u →
      (∀ y ∈ ball 0 R, ‖(D u y, D (D u) y)‖ ≤ H) ∧
      ∀ y ∈ ball 0 R, ∀ z ∈ ball 0 R,
        ‖D (D u) y - D (D u) z‖ ≤ H * dist y z ^ ((1 : ℝ) / 2) := by
  obtain ⟨B, ν, hB, hν, hMB, hjet⟩ :=
    slope_graphbound_coefficients hl hL (zero_lt_one.trans_le (le_max_right M 1))
  obtain ⟨J, _, hbound⟩ := slope_hessian hR' hν hB
  obtain ⟨C, _, hgraph⟩ := graphbound_of_graph_equation hl hL M hR hR'
    (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  let H := max (max B J) C
  have hB' : B ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hJ' : J ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨H, hB.trans_le hB', ?_⟩
  intro F hh hf hU hell q n t i u ht ht' hn hi hu
  have hs := fun y hy => (hu.2.1 y hy).trans (le_max_left M 1)
  obtain ⟨ha, he, hal, hsize, hfl⟩ :=
    hjet F hh hf hU hell q n t 1 i u ht ht' hn hi hu.1 hs hu.2.2.1
  have hess := hbound _ _ u hu.1 (fun y hy => (hs y hy).trans hMB)
    ha he hsize hal hfl (dt_equation hh hf hn hi hu)
  obtain ⟨_, _, _, _, hho, _⟩ :=
    hgraph F hh hf hU hell q n t i u ht ht' hn hi hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  constructor
  · intro y hy
    rw [Prod.norm_def]
    exact max_le ((hs y (ball_subset_ball hR'.le hy)).trans (hMB.trans hB'))
      ((hess y hy).trans hJ')
  · intro y hy z hz
    exact (hho y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg dist_nonneg _))

end RemovableSingularityLean.LocalGeometry
