/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFootCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The relaxed cutoff and the physical chart at the normal foot

§6. Keep the original radius R fixed for the reverse
comparison. This keeps the same logarithmic band even at the
endpoints. Changing back to the cap of the upper point costs
at most the intrinsic travel allowance.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set
open scoped ENNReal NNReal

theorem tube_foot_margin {c p : E3} {Ω k : Set E3} {R σ : ℝ} (hR : 0 < R)
    (hσ : 0 < σ) (hcap : σ ≤ R / 100) (hd : ‖p - c‖ ≤ R / 100)
    (hball : closedBall c (R / 20) ⊆ Ω ∩ k) :
    closedBall p σ ⊆ Ω ∧ ∀ z ∈ ball (0:E3) 1, p + σ • z ∈ k := by
  have H : closedBall p σ ⊆ Ω ∩ k := by
    refine Subset.trans ?_ hball
    intro x hx
    rw [mem_closedBall] at hx ⊢
    rw [← dist_eq_norm] at hd
    exact (dist_triangle x p c).trans (by linarith only [hR,hx,hcap,hd])
  refine ⟨H.trans inter_subset_left,?_⟩
  intro z hz
  apply H.trans inter_subset_right
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hσ.le]
  exact mul_le_of_le_one_right hσ.le (mem_ball_zero_iff.mp hz).le

theorem tube_foot_bounds {T : Set E3} {c p y : E3} {l₀ σ t : ℝ}
    (hR : 0 < ‖c‖) (hcap : σ ≤ ‖c‖ / 100) (hcut : l₀ / 20 ≤ σ / ‖c‖)
    (ht : 0 < t) (ht' : t ≤ σ / 12) (hy : ‖y - c‖ ≤ t)
    (hl : (1 - 1 / 2) * σ ≤ cappedRadius T (‖y‖ / 100) y)
    (hd : intrinsicEDist T y p ≤ ENNReal.ofReal (3 * t)) :
    let a := cappedRadius T (‖c‖ / 100) p
    ‖p - c‖ ≤ ‖c‖ / 100 ∧ l₀ / 100 ≤ a / ‖c‖ ∧
      cappedRadius T (‖y‖ / 100) y ≤ a + 3 * t := by
  intro a
  have hnorm := (norm_sub_norm_le y c).trans hy
  have hb : cappedRadius T (‖y‖ / 100) y ≤ a + 3 * t :=
    tube_foot_cap (by positivity) (by positivity) hd (by linarith only [hnorm,ht])
  have H := (edist_le_intrinsicEDist T y p).trans hd
  rw [edist_dist,dist_comm,dist_eq_norm,ENNReal.ofReal_le_ofReal_iff (by positivity)] at H
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub p y c).trans
    (by linarith only [H,ht',hcap,hy,hR]),?_,hb⟩
  rw [le_div_iff₀ hR] at hcut ⊢
  linarith only [hcut,hl,hb,ht',ht]

end RemovableSingularityLean.OneSidedCurvature
