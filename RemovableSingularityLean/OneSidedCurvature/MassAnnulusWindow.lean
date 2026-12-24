/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Neighborhoods of the annulus

§4 and §6. The closed annulus contains the short
balls around the test region and stays inside the open cutoff window
and the quarter ball.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric

theorem mass_annulus_window {R : ℝ} (hr : 0 < R) (hr' : R ≤ 1 / 16) :
    let V := {x : E3 | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R}
    let K := {x : E3 | R/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3*R}
    let W := {x : E3 | R/4 < ‖x‖ ∧ ‖x‖ < 4*R}
    IsCompact K ∧ IsOpen W ∧ V ⊆ K ∧ K ⊆ W ∩ ball 0 (1/4) ∧
      ∀ t ∈ Ioc (0 : ℝ) (1/200), ∀ x ∈ V, closedBall x (3 * (2 * R * t)) ⊆ K := by
  intro V K W
  have hc : IsClosed K := isClosed_Icc.preimage continuous_norm
  have hb : K ⊆ closedBall (0 : E3) (3*R) := fun _ h => mem_closedBall_zero_iff.mpr h.2
  have ho : IsOpen W := isOpen_Ioo.preimage continuous_norm
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset hc hb, ho, ?_, ?_, ?_⟩
  · rintro x ⟨hl,hu⟩
    exact ⟨by linarith only [hr,hl],by linarith only [hr,hu]⟩
  · rintro x ⟨hl,hu⟩
    exact ⟨⟨by linarith only [hr,hl],by linarith only [hr,hu]⟩,
      mem_ball_zero_iff.mpr (by linarith only [hr',hu])⟩
  rintro t ht x ⟨hl,hu⟩ y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  have hd := abs_le.mp ((abs_norm_sub_norm_le y x).trans hy)
  have ht' := mul_le_mul_of_nonneg_left ht.2 hr.le
  exact ⟨by linarith only [hr,hl,hd.1,ht'],by linarith only [hr,hu,hd.2,ht']⟩

end RemovableSingularityLean.OneSidedCurvature
