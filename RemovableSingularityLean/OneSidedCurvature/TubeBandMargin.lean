/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import Mathlib.Tactic.Linarith

/-!
# The remaining radius after moving the center

§6. The intrinsic distance controls the loss in the
capped radius and the displacement in the ambient space. The same
remaining radius works for both the closed and open ball inclusions.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set

theorem tube_band_margin {T Ω k : Set E3} {x c : E3} {R σ ξ : ℝ}
    (hσ : 0 < σ) (hξ : ξ ∈ Ioc (0 : ℝ) 1) (hs : σ ≤ cappedRadius T (R / 100) x)
    (hΩ : closedBall x σ ⊆ Ω) (hk : ∀ z ∈ ball (0 : E3) 1, x + σ • z ∈ k)
    (hc : intrinsicEDist T x c ≤ ENNReal.ofReal ((1 - ξ) * σ)) :
    ξ * σ ≤ cappedRadius T (R / 100) c ∧ closedBall c (ξ * σ) ⊆ Ω ∧
      ∀ z ∈ ball (0 : E3) 1, c + (ξ * σ) • z ∈ k := by
  have hn := mul_nonneg (sub_nonneg.mpr hξ.2) hσ.le
  have hd := (edist_le_intrinsicEDist T x c).trans hc
  rw [edist_dist,ENNReal.ofReal_le_ofReal_iff hn,dist_comm] at hd
  refine ⟨?_,?_,?_⟩
  · have hr := (edist_cappedRadius_le T (R / 100) x c).trans hc
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff hn,Real.dist_eq] at hr
    linarith only [hs,(abs_le.mp hr).2]
  · intro y hy
    exact hΩ (mem_closedBall.mpr (by linarith only [dist_triangle y c x,mem_closedBall.mp hy,hd]))
  intro z hz
  let y := c + (ξ * σ) • z
  have hp := mul_pos hξ.1 hσ
  have hy : dist y c < ξ * σ := by
    rw [dist_eq_norm,show y - c = (ξ * σ) • z from add_sub_cancel_left _ _,
      norm_smul,Real.norm_of_nonneg hp.le]
    exact mul_lt_of_lt_one_right hp (mem_ball_zero_iff.mp hz)
  have hy' : σ⁻¹ • (y - x) ∈ ball (0 : E3) 1 := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hσ).le,
      ← dist_eq_norm,inv_mul_lt_iff₀ hσ,mul_one]
    linarith only [dist_triangle y c x,hy,hd]
  simpa only [smul_inv_smul₀ hσ.ne',add_sub_cancel] using hk _ hy'

end RemovableSingularityLean.OneSidedCurvature
