/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTJetSolution
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The derivatives and jet of the sheet difference

§2. Use the same height and slope pair for subtraction of
the two equations and for averaging on the segment.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

/-- Height and Euclidean slope at a fixed base point. -/
@[expose] noncomputable def dtJet (u : Plane → ℝ) (y : Plane) : ℝ × Plane :=
  (u y, gradient u y)

theorem dt_jet_norm (u : Plane → ℝ) (y : Plane) :
    ‖(dtJet u y).2‖ = ‖D u y‖ ∧ ‖dtJet u y‖ ≤ |u y| + ‖D u y‖ := by
  have he : ‖gradient u y‖ = ‖D u y‖ := by
    rw [← (toDual ℝ Plane).norm_map (gradient u y), toDual_gradient]
  refine ⟨he, ?_⟩
  rw [dtJet, Prod.norm_def, he, Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem dt_jet_sub {u v : Plane → ℝ} {y : Plane}
    (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) :
    dtJet v y - dtJet u y = dtJet (v - u) y ∧
    D (D (v - u)) y = D (D v) y - D (D u) y := by
  have h : D (v - u) =ᶠ[𝓝 y] D v - D u := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with z hz hz'
    exact fderiv_sub (hz'.differentiableAt (by decide)) (hz.differentiableAt (by decide))
  constructor
  · refine Prod.ext ?_ ?_
    · rfl
    change gradient v y - gradient u y = gradient (v - u) y
    apply (toDual ℝ Plane).injective
    rw [map_sub, toDual_gradient, toDual_gradient, toDual_gradient, h.self_of_nhds]
    rfl
  · exact h.fderiv_eq.trans (fderiv_sub
      ((hv.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero))

theorem dt_trace_sub {u v : Plane → ℝ} {y : Plane} (A : Fin 2 → Fin 2 → ℝ)
    (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) :
    (∑ a, ∑ b, A a b * D (D (v - u)) y (e a) (e b)) =
      (∑ a, ∑ b, A a b * D (D v) y (e a) (e b)) -
      (∑ a, ∑ b, A a b * D (D u) y (e a) (e b)) := by
  simp only [(dt_jet_sub hu hv).2, sub_apply, mul_sub, Finset.sum_sub_distrib]

end RemovableSingularityLean.LocalGeometry
