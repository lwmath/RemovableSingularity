/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBallTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small tilt persists on an intrinsic neighborhood

§4. Lower the cap at the center to half the available radius.
The intrinsic Lipschitz bound then controls the new radius at a
nearby point. Large tilt there would persist back to the center.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal

theorem tube_wall_spread {L : ℝ} (hL : 0 ≤ L) :
    ∃ a ∈ Ioc (0 : ℝ) (1 / 4), ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {d ρ : ℝ},
      ‖e‖ = 1 → (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → x ∈ S → closedBall x ρ ⊆ U → ρ ∈ Ioc (0 : ℝ) 1 →
      ρ ≤ cappedRadius S d x → tubeTilt S e w x < 1 / 32 →
      ∀ y ∈ S, intrinsicEDist S x y < E (a * ρ) → tubeTilt S e w y < 1 / 8 := by
  let δ : ℝ := 1 / 8
  have hδ : 0 < δ := by norm_num [δ]
  let α := min (1 / 4) (min ((δ / 16) ^ 2 / 10) (δ / 4 / (L + 1)))
  have ha : α ∈ Ioc (0 : ℝ) (1 / 4) := ⟨by unfold α; positivity,min_le_left _ _⟩
  have ha' : 10 * α ≤ (δ / 16) ^ 2 :=
    (le_div_iff₀' (by norm_num : (0 : ℝ) < 10)).mp
      ((min_le_right _ _).trans (min_le_left _ _))
  have ham : L * α ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.1.le).trans
      ((le_div_iff₀' (by positivity : 0 < L + 1)).mp
        ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨α / 2,⟨half_pos ha.1,(half_le_self ha.1.le).trans ha.2⟩,?_⟩
  intro S U e x w d ρ he hw hd hm hs hx hu hρ hr hf y hy hxy
  have hρ' := hρ.1
  have ht := half_pos hρ'
  have ht' := half_le_self hρ'.le
  have hsmall : α / 2 * ρ ≤ ρ / 4 := by
    linarith only [mul_le_mul_of_nonneg_right ha.2 hρ'.le,hρ']
  have hdxy := (edist_le_intrinsicEDist S x y).trans_lt hxy
  rw [edist_dist,dist_comm,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hdxy
  have hyu : closedBall y (ρ / 2) ⊆ U := by
    intro z hz
    refine hu (mem_closedBall.mpr ((dist_triangle z y x).trans ?_))
    linarith only [mem_closedBall.mp hz,hdxy,hsmall,hρ']
  have hcap : ρ / 2 ≤ cappedRadius S (ρ / 2) x := by
    have hc := ENNReal.ofReal_le_ofReal hr
    rw [ofReal_cappedRadius] at hc
    rw [← ENNReal.ofReal_le_ofReal_iff (cappedRadius_pos hs ht hx).le,ofReal_cappedRadius]
    exact le_min le_rfl ((ENNReal.ofReal_le_ofReal ht').trans (le_min_iff.mp hc).2)
  have hc := (edist_cappedRadius_le S (ρ / 2) x y).trans_lt hxy
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)] at hc
  have hyr : ρ / 2 / 2 ≤ cappedRadius S (ρ / 2) y := by
    linarith only [(abs_lt.mp hc).2,hcap,hsmall]
  by_contra! hlarge
  have hyx : intrinsicEDist S y x < E (α * (ρ / 2)) := by
    rwa [intrinsicEDist_comm,show α * (ρ / 2) = α / 2 * ρ by ring]
  have h := (tube_ball_tilt he hw hd hm hs hy hyu hL hδ ⟨ht,ht'.trans hρ.2⟩ ha ha'
    ham hlarge hyr x hx hyx).2.2
  unfold δ at h
  linarith only [h,hf]

end RemovableSingularityLean.OneSidedCurvature
