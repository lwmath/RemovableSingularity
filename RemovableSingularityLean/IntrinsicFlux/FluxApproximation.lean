/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngularDError
public import RemovableSingularityLean.IntrinsicFlux.FluxBoundedInputs
import Mathlib.Tactic.Positivity

/-!
# The smooth covectors in the intrinsic flux estimate

§5. The bounds for B, its angular derivative and β
sum to at most (π + 3) M, with M chosen before σ. Their two uniform
errors sum to at most σ. The ambient derivative bound D is selected
only after σ, still before the surface and its frames.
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

theorem flux_approximation {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ M : ℝ, 0 < M ∧ ∀ σ : ℝ, 0 < σ →
    ∃ B : Data → Cov, ∃ β : E3 × E3 → Cov, ∃ D : ℝ, 0 < D ∧
      ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ β ∧
      (∀ p ∈ fluxFrames, B p p.1.2 = 0 ∧ ‖B p‖ ≤ π * M ∧
        ‖fluxAngularD B p‖ ≤ 2*M ∧ ‖fderiv ℝ B p‖ ≤ D ∧
        (∫ t in (0 : ℝ)..2*π, B (fluxOrbit p t)) = 0) ∧
      (∀ p ∈ T, β p p.2 = 0 ∧ ‖β p‖ ≤ M ∧ ‖fderiv ℝ β p‖ ≤ D ∧
        ‖β p - (fluxBetaSphere F p).toContinuousLinearMap‖ ≤ σ/3) ∧
      ∀ x ∈ K, ∀ n b : E3, ‖n‖ = 1 → ‖b‖ = 1 → ⟪n,b⟫ = 0 →
        let p : Data := ((x,n),fluxOrientedFrame n b)
        ‖fluxAngularD B p - (fluxLFrame F p).toContinuousLinearMap‖ ≤ 2*(σ/3) := by
  obtain ⟨M,hM,h⟩ := flux_bounded_inputs hl hh hf hell
  refine ⟨M,hM,?_⟩
  intro σ hσ
  obtain ⟨A,β,hA,hβ,ha,hb⟩ := h σ hσ
  have hB := flux_primitive_smooth hA
  have hc : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨d,hd⟩ := flux_frames_compact.exists_bound_of_continuousOn
    (hB.continuous_fderiv (by simp)).continuousOn
  obtain ⟨c,hc'⟩ := hc.exists_bound_of_continuousOn
    (hβ.continuous_fderiv (by simp)).continuousOn
  let D := max 1 (max d c)
  have hdD : d ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hcD : c ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fluxPrimitive A,β,D,one_pos.trans_le (le_max_left _ _),hB,hβ,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hav,hsize⟩ := flux_primitive_bounds (A := A) (M := M)
      (fun q hq => (ha q hq).2.1) hp
    have ht := flux_primitive_tangent hA.continuous (fun q hq => (ha q hq).1) hp
    refine ⟨ht.1,hsize,?_,(hd p hp).trans hdD,(flux_primitive_angular hA.continuous p).2⟩
    rw [flux_angular_D_eq hA.continuous,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (ha p hp).2.1 hav)
  · intro p hp
    exact ⟨(hb p hp).1,(hb p hp).2.1,(hc' p hp).trans hcD,(hb p hp).2.2⟩
  · intro x hx n b hn hu ho
    exact flux_angular_D_error hl hf hell hA.continuous (fun q hq => (ha q hq).2.2)
      hx hn hu ho

end RemovableSingularityLean.IntrinsicFlux
