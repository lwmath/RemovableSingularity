/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteDiskEquation
public import RemovableSingularityLean.RemovalCriteria.WhiteScaleHolder
import RemovableSingularityLean.RemovalCriteria.WhiteDecay
import Mathlib.Tactic.NormNum

/-!
# Interior regularity of the filled comparison graph

§1. Apply the linear interior estimate to the actual solution for
each exponent. The frame, domain and scale are independent of the exponent.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E3) 1

theorem white_comparison_holder {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {n : E3} {v : ℝ → E3 → ℝ} {a h d r : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
    (hn : ‖n‖ = 1) (hi : ∀ y, ⟪n, i y⟫ = 0) (hd : d ≤ 1)
    (hv : comparisonDisks (fun y => F (h • y)) n v d)
    (hh₀ : 0 < h) (hh₁ : h < 1 / 4) (ha : 0 < a) (hr : r ≤ a * (1 / 32)) :
    let u := fun y : Plane => a * (v 0 ∘ i) (a⁻¹ • y)
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ ball (0 : Plane) r, ∀ z ∈ ball (0 : Plane) r,
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ C * dist y z ^ γ := by
  obtain ⟨hspan, hg⟩ := white_disk_equation (F := F) (h := h) hn hi hd hv
  have hc := white_scale_holder (f := v 0 ∘ i) ha (by norm_num : (0 : ℝ) < 1 / 32)
    (fun y hy => (hg y (ball_subset_ball (by norm_num : (1 / 32 : ℝ) ≤ 1 / 16) hy)).1) (by
      intro γ hγ hγ'
      obtain ⟨C, hC, h⟩ := white_interior_holder hl hh hf hell hγ hγ' (1 / 16)
        (by constructor <;> norm_num)
      rw [show (1 : ℝ) / 16 / 2 = 1 / 32 by norm_num] at h
      exact ⟨C, hC, h 0 _ (by norm_num) hh₀ hh₁ n i (v 0 ∘ i) hn hspan hg⟩)
  intro u γ hγ hγ'
  obtain ⟨C, hC, h⟩ := hc γ hγ hγ'
  exact ⟨C, hC, fun y hy z hz => h y (ball_subset_ball hr hy) z (ball_subset_ball hr hz)⟩

end RemovableSingularityLean.RemovalCriteria
