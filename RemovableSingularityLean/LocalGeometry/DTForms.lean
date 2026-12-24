/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTGap
public import RemovableSingularityLean.LocalGeometry.DTInterpolate
import Mathlib.Tactic.NormNum

/-!
# Curvature differences from the central height alone

§2. At common graph coordinates and in graph units, the second
fundamental forms converge uniformly as the central gap tends to zero.
The power rate uses the exponent one half in the graph Hessian bound.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

theorem dt_forms {l L M r : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hM : 0 < M) (hr : 0 < r) (hr' : r < 1) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun b : ℝ => C * b ^ ((3 : ℝ)⁻¹)) (𝓝 0) (𝓝 0) ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (t : ℝ) (i : E →ₗᵢ[ℝ] E3) (u v : E → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n t i M u → dt_solution F q n t i M v →
      (∀ y ∈ ball 0 1, u y < v y) →
      ∀ x ∈ ball 0 r,
        let a := C * ((v - u) 0) ^ ((3 : ℝ)⁻¹)
        ‖D (D (v - u)) x‖ ≤ a ∧
        ‖graphShape (D v x) (D (D v) x) - graphShape (D u x) (D (D u) x)‖ ≤ a ∧
        ‖dtGraphForm (D v x) (D (D v) x) - dtGraphForm (D u x) (D (D u) x)‖ ≤ a := by
  obtain ⟨R,hrR,hR⟩ := exists_between hr'
  obtain ⟨B,hB,hgap⟩ := dt_gap hl hL hM (hr.trans hrR) hR
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  obtain ⟨C,hC,hI⟩ := dt_interpolate hl hL M hr hrR hR hB
  refine ⟨C,hC,dt_interp_tendsto C,?_⟩
  intro F hh hf hU hell q n t i u v ht ht' hn hi hu hv ho
  have hb := (hgap F hh hf hU hell q n t i u v ht ht' hn hi hu hv ho).1
  exact hI F hh hf hU hell q n t i u v ht ht' hn hi hu hv
    (sub_pos.mpr (ho 0 (mem_ball_self one_pos))) (fun y hy => (hb.1 y hy).2)

end RemovableSingularityLean.LocalGeometry
