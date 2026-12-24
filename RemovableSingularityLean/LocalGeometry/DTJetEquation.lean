/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTJetDifference
public import RemovableSingularityLean.LocalGeometry.DTJetSegment
import Mathlib.Tactic.Positivity

/-!
# The linear equation for the difference of two classical graph solutions

§2. Keep the principal matrix at the second solution, and freeze
the lower Hessian inside the residual before averaging its derivative
over the segment from the first jet to the second.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

local notation "Jet" => ℝ × Plane
local notation "Hess" => Plane →L[ℝ] Plane →L[ℝ] ℝ

variable {F : E3 → E3 → ℝ} {q n : E3} {t M L H : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
  {y : Plane} {u v : Plane → ℝ}

private theorem dt_residual_solution
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    (hu : dt_solution F q n t i M u) (hy : y ∈ ball 0 1) (T : Hess) :
    let Z := fun y => (q + t • (i y + u y • n), n - i (gradient u y))
    let P := fun y => D (D (F (Z y).1)) (Z y).2
    dtResidual F q n t i y T (dtJet u y) =
      (∑ a, ∑ b, P y (i (e a)) (i (e b)) * D (D u) y (e a) (e b)) -
      (∑ a, ∑ b, P y (i (e a)) (i (e b)) * T (e a) (e b)) := by
  intro Z P
  rw [dt_equation hh hf hn hi hu y hy]
  have h : (dtArguments q n t i y (dtJet u y)).1 ∈ Ω := hu.2.2.1 y hy
  exact (dt_residual_regular (dt_jet_regular hn hi hf h) T).2

/-- The lower order terms are a single bounded covector acting on
the pair consisting of the difference and its gradient. -/
theorem dt_averaged_equation (hM : 0 < M) (hL : 0 < L) (hH : 0 < H)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hU : ∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
      ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L)
    (ht : 0 < t) (ht' : t ≤ 1) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    (hu : dt_solution F q n t i M u) (hv : dt_solution F q n t i M v)
    (hy : y ∈ ball 0 1) (hT : ‖D (D u) y‖ ≤ H) :
    let w := v - u
    let Z := fun y => (q + t • (i y + v y • n), n - i (gradient v y))
    let P := fun y => D (D (F (Z y).1)) (Z y).2
    let B := dtAverage (dtResidual F q n t i y (D (D u) y)) (dtJet u y) (dtJet v y)
    ‖B‖ ≤ (3 * ((1 + (M + 1)) * L) * (1 + 4 * H)) ∧
      (∑ a, ∑ b, P y (i (e a)) (i (e b)) * D (D w) y (e a) (e b)) =
        B (w y, gradient w y) := by
  intro w Z P B
  obtain ⟨he, hb⟩ := dt_segment (q := q) (y := y) (p := dtJet u y) (r := dtJet v y)
    hM hL hH hh hf hU ht ht' hn hi hT (hu.2.2.1 y hy) (hv.2.2.1 y hy)
    ((dt_jet_norm u y).1.trans_le (hu.2.1 y hy)) ((dt_jet_norm v y).1.trans_le (hv.2.1 y hy))
  refine ⟨hb, ?_⟩
  rw [dt_residual_solution hh hf hn hi hv hy, dt_residual_solution hh hf hn hi hu hy,
    sub_self, sub_zero, (dt_jet_sub (hu.1 y hy) (hv.1 y hy)).1] at he
  exact (dt_trace_sub (fun a b => P y (i (e a)) (i (e b))) (hu.1 y hy) (hv.1 y hy)).trans he

end RemovableSingularityLean.LocalGeometry
