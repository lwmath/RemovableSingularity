/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSmoothInputs
import Mathlib.Tactic.Positivity

/-!
# Bounds before choosing the approximation accuracy

§5. Compactness bounds the two continuous targets.
Approximation at accuracy at most one keeps both smooth inputs
bounded by a constant fixed before σ.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1
local notation "T" => (Set.prod K (sphere (0 : E3) 1))

theorem flux_bounded_inputs {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ M : ℝ, 0 < M ∧ ∀ σ : ℝ, 0 < σ → ∃ A : Data → Cov, ∃ B : E3 × E3 → Cov,
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      (∀ p ∈ fluxFrames, A p p.1.2 = 0 ∧ ‖A p‖ ≤ M ∧
        ‖A p - (fluxLFrame F p).toContinuousLinearMap‖ ≤ σ/3) ∧
      ∀ p ∈ T, B p p.2 = 0 ∧ ‖B p‖ ≤ M ∧
        ‖B p - (fluxBetaSphere F p).toContinuousLinearMap‖ ≤ σ/3 := by
  obtain ⟨L,hL⟩ := flux_frames_compact.exists_bound_of_continuousOn
    (flux_L_continuous hl hf hell)
  have hc : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (flux_beta_continuous hl hf hell)
  refine ⟨1 + (|L| + |R|),by positivity,?_⟩
  intro σ hσ
  obtain ⟨A,B,hA,hB,ha,hb⟩ := flux_smooth_inputs hl hh hf hell (min 1 (σ/3)) (by positivity)
  have hsize {u v : Cov} (h : ‖u - v‖ ≤ min 1 (σ/3)) (hv : ‖v‖ ≤ |L| + |R|) :
      ‖u‖ ≤ 1 + (|L| + |R|) ∧ ‖u - v‖ ≤ σ/3 := by
    refine ⟨?_,h.trans (min_le_right _ _)⟩
    exact (norm_le_norm_sub_add u v).trans (add_le_add (h.trans (min_le_left _ _)) hv)
  refine ⟨A,B,hA,hB,fun p hp => ⟨(ha p hp).1,hsize (ha p hp).2 ?_⟩,
    fun p hp => ⟨(hb p hp).1,hsize (hb p hp).2 ?_⟩⟩
  · exact (hL p hp).trans ((le_abs_self L).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · exact (hR p hp).trans ((le_abs_self R).trans (le_add_of_nonneg_left (abs_nonneg _)))

end RemovableSingularityLean.IntrinsicFlux
