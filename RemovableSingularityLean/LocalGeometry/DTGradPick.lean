/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLPick
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point selection in a moving disk

Apply the planar selection lemma to a rescaled gradient norm at
§2. Keep the spatial and vertical factors explicit.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

theorem dt_gradient_pick :
    ∃ L : ℝ, 0 < L ∧ ∀ (v : Plane → ℝ) (x : Plane) (r c : ℝ),
      0 < r → r ≤ 1 → 0 < c →
      (∀ y ∈ ball x r, ContDiffAt ℝ 2 v y) → L < c * (r * ‖D v x‖) →
      ∃ (a : Plane) (s : ℝ), 0 < s ∧ s ≤ 1 ∧ c * (s * ‖D v a‖) = 1 ∧
        ∀ z ∈ ball (0 : Plane) 1, a + s • z ∈ ball x r ∧
          c * (s * ‖D v (a + s • z)‖) ≤ 2 := by
  obtain ⟨L, hL, hpick⟩ := slope_pick (by norm_num : (1:ℝ)/2 < 1) zero_lt_one zero_lt_one
  refine ⟨L, hL, ?_⟩
  intro v x r c hr hr' hc hv hbig
  let β := fun z => x + r • z
  let F := fun z => c * (r * ‖D v (β z)‖)
  have hsub (z) (hz : z ∈ ball (0 : Plane) 1) : β z ∈ ball x r := by
    rw [mem_ball, show dist (β z) x = ‖r • z‖ by simp [β, dist_eq_norm],
      norm_smul_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz)
  have hF : ContinuousOn F (ball (0 : Plane) 1) := by
    intro z hz
    have h := (hv _ (hsub z hz)).fderiv_right (m := 1) (by decide)
    have hβ : ContinuousAt β z := continuousAt_const.add (continuousAt_id.const_smul r)
    exact (continuousAt_const.mul
      (continuousAt_const.mul (h.continuousAt.comp hβ).norm)).continuousWithinAt
  have h₀ : L < F 0 := by simpa only [F, β, smul_zero, add_zero] using hbig
  obtain ⟨a,t,ht,ht',hn,h⟩ := hpick F hF (fun z _ => by unfold F; positivity)
    ⟨0,mem_ball_self (by norm_num),h₀⟩
  have hα (z) : β a + (r * t) • z = β (a + t • z) := by
    unfold β
    rw [smul_add, mul_smul, add_assoc]
  have hmul (z) : c * (r * t * ‖D v (β z)‖) = t * F z := by unfold F; ring
  refine ⟨β a, r*t, by positivity, (mul_le_of_le_one_left ht.le hr').trans ht',
    (hmul a).trans hn, ?_⟩
  intro z hz
  rw [hα, hmul]
  exact ⟨hsub _ (h z hz).1, (h z hz).2⟩

end RemovableSingularityLean.LocalGeometry
