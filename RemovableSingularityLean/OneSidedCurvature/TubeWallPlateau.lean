/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concave truncation for the wall comparison

§4. The cubic positive part makes both derivatives vanish
at the cutoff. The bounds for the first and second derivatives are
relative to the truncated height, uniformly in the cutoff level.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology

/-- Concave height truncation, constant above the level a. -/
@[expose] noncomputable def tubeWallPlateau (a s : ℝ) : ℝ :=
  a / 3 * (1 - max (1 - s / a) 0 ^ 3)

private theorem tube_plateau_power (s : ℝ) (n : ℕ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ (n + 2))
      (((n + 2 : ℕ) : ℝ) * max s 0 ^ (n + 1)) s := by
  let f := fun t : ℝ => max t 0 ^ (n + 2)
  let d := ((n + 2 : ℕ) : ℝ) * max s 0 ^ (n + 1)
  have hl (h : s ≤ 0) : HasDerivWithinAt f d (Iic 0) s := by
    have hz : d = 0 := by simp [d,max_eq_right h]
    rw [hz]
    refine (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt.congr_of_mem ?_ h
    intro t ht
    simp [f,max_eq_right (mem_Iic.mp ht)]
  have hr (h : 0 ≤ s) : HasDerivWithinAt f d (Ici 0) s := by
    have hp : HasDerivAt (fun t : ℝ => t ^ (n + 2)) d s := by
      simpa [d,max_eq_left h] using (hasDerivAt_id' s).fun_pow (n + 2)
    refine hp.hasDerivWithinAt.congr_of_mem ?_ h
    intro t ht
    simp only [f,max_eq_left (mem_Ici.mp ht)]
  rcases lt_trichotomy s 0 with h|h|h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((hl h.le).union (hr h.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

variable {a s : ℝ}

theorem tube_wall_plateau_diff (ha : 0 < a) (s : ℝ) :
    HasDerivAt (tubeWallPlateau a) (max (1 - s / a) 0 ^ 2) s ∧
    HasDerivAt (deriv (tubeWallPlateau a)) (-(2 / a) * max (1 - s / a) 0) s := by
  have hd (t : ℝ) := ((hasDerivAt_id' t).div_const a).const_sub 1
  have h (t : ℝ) : HasDerivAt (tubeWallPlateau a) (max (1 - t / a) 0 ^ 2) t := by
    have hp := (((tube_plateau_power (1 - t / a) 1).comp t (hd t)).const_sub 1).const_mul (a / 3)
    convert hp using 1
    · rfl
    norm_num
    field_simp
  refine ⟨h s,?_⟩
  rw [show deriv (tubeWallPlateau a) = fun t => max (1 - t / a) 0 ^ 2 from
    funext fun t => (h t).deriv]
  convert (tube_plateau_power (1 - s / a) 0).comp s (hd s) using 1
  · rfl
  norm_num
  ring

theorem tube_wall_plateau_c2 (ha : 0 < a) : ContDiff ℝ 2 (tubeWallPlateau a) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,contDiff_succ_iff_deriv,contDiff_one_iff_deriv]
  refine ⟨fun t => (tube_wall_plateau_diff ha t).1.differentiableAt,by simp,
    fun t => (tube_wall_plateau_diff ha t).2.differentiableAt,?_⟩
  rw [show deriv (deriv (tubeWallPlateau a)) = fun t => -(2 / a) * max (1 - t / a) 0 from
    funext fun t => (tube_wall_plateau_diff ha t).2.deriv]
  exact continuous_const.mul ((continuous_const.sub (continuous_id.div_const a)).max continuous_const)

theorem tube_wall_plateau_flat (ha : 0 < a) (hs : a ≤ s) :
    tubeWallPlateau a s = a / 3 ∧ deriv (tubeWallPlateau a) s = 0 := by
  have h := sub_nonpos.mpr ((one_le_div ha).mpr hs)
  simp [tubeWallPlateau,(tube_wall_plateau_diff ha s).1.deriv,max_eq_right h]

theorem tube_wall_plateau_bounds (ha : 0 < a) (hs : 0 < s) :
    0 < tubeWallPlateau a s ∧ tubeWallPlateau a s ≤ s ∧
      s * deriv (tubeWallPlateau a) s ≤ tubeWallPlateau a s ∧
      0 ≤ deriv (tubeWallPlateau a) s ∧ deriv (deriv (tubeWallPlateau a)) s ≤ 0 ∧
      -(s ^ 2) * deriv (deriv (tubeWallPlateau a)) s ≤ 6 * tubeWallPlateau a s := by
  obtain ⟨h₁,h₂⟩ := tube_wall_plateau_diff ha s
  rw [h₁.deriv,h₂.deriv]
  rcases le_total a s with h|h
  · rw [(tube_wall_plateau_flat ha h).1,max_eq_right (sub_nonpos.mpr ((one_le_div ha).mpr h))]
    norm_num
    repeat' constructor
    all_goals linarith
  let r := 1 - s / a
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one ha).mpr h)
  have hr' : r ≤ 1 := sub_le_self _ (div_nonneg hs.le ha.le)
  have hr₂ : r ^ 2 ≤ r := by rw [sq]; exact mul_le_of_le_one_right hr hr'
  have he : tubeWallPlateau a s = s / 3 * (1 + r + r ^ 2) := by
    rw [tubeWallPlateau,max_eq_left hr]
    unfold r
    field_simp
    ring
  rw [he,max_eq_left hr]
  have hq := mul_le_mul_of_nonneg_left hr₂ hs.le
  have hb := mul_le_mul_of_nonneg_left hr' hs.le
  refine ⟨by positivity,by linarith only [hq,hb],by linarith only [hq,hb],
    sq_nonneg _,mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) hr,?_⟩
  have hu : s / a * r ≤ 1 := (mul_le_of_le_one_right (by positivity) hr').trans
    ((div_le_one ha).mpr h)
  rw [show -(s ^ 2) * (-(2 / a) * r) = 2 * s * (s / a * r) by ring]
  exact (mul_le_of_le_one_right (by positivity) hu).trans
    (by linarith only [mul_nonneg hs.le hr,mul_nonneg hs.le (sq_nonneg r)])

end RemovableSingularityLean.OneSidedCurvature
