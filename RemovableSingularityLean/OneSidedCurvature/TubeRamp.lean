/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A C¹ test for the positive part of the height gap

§4. The transition from zero to unit slope is linear on
[0, δ]. Bounding the ramp by t times its own slope keeps the weight
needed to absorb the gradient term in the low-height test.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology

/-- A quadratic interpolation between zero and a translated linear function. -/
@[expose] noncomputable def tubeRamp (δ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < δ then t ^ 2 / (2 * δ) else t - δ / 2

/-- The slope of the ramp for a positive transition width. -/
@[expose] noncomputable def tubeSlope (δ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else min (t / δ) 1

variable {δ t : ℝ}

theorem tube_slope_one (hd : 0 < δ) (ht : δ ≤ t) : tubeSlope δ t = 1 := by
  rw [tubeSlope,ite_eq_right (hd.trans_le ht).not_ge,min_eq_right ((one_le_div hd).mpr ht)]

private theorem tube_middle (hd : 0 < δ) (ht : t ∈ Icc 0 δ) :
    tubeRamp δ t = t ^ 2 / (2 * δ) ∧ tubeSlope δ t = t / δ := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    simp [tubeRamp,tubeSlope]
  rw [tubeRamp,tubeSlope,ite_eq_right h.not_ge,ite_eq_right h.not_ge,
    min_eq_left ((div_le_one hd).mpr ht.2)]
  rcases ht.2.lt_or_eq with h' | h'
  · rw [ite_eq_left h']
    exact ⟨rfl,rfl⟩
  subst t
  rw [ite_eq_right (lt_irrefl _),sq,mul_comm (2 : ℝ) δ,mul_div_mul_left _ _ hd.ne']
  exact ⟨by ring,rfl⟩

theorem tube_ramp_diff (hd : 0 < δ) (t : ℝ) :
    HasDerivAt (tubeRamp δ) (tubeSlope δ t) t := by
  have hl (h : t ≤ 0) : HasDerivWithinAt (tubeRamp δ) (tubeSlope δ t) (Iic 0) t := by
    rw [tubeSlope,ite_eq_left h]
    refine (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_of_mem ?_ h
    intro x hx
    exact ite_eq_left (mem_Iic.mp hx)
  have hm (h : t ∈ Icc 0 δ) :
      HasDerivWithinAt (tubeRamp δ) (tubeSlope δ t) (Icc 0 δ) t := by
    have hq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id' t).fun_pow 2
    have hq' := hq.div_const (2 * δ)
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hq'
    rw [(tube_middle hd h).2]
    exact hq'.hasDerivWithinAt.congr_of_mem (fun _ hx => (tube_middle hd hx).1) h
  have hr (h : δ ≤ t) : HasDerivWithinAt (tubeRamp δ) (tubeSlope δ t) (Ici δ) t := by
    rw [tube_slope_one hd h]
    have ha : HasDerivAt (fun x => x - δ / 2) 1 t := (hasDerivAt_id' t).sub_const (δ / 2)
    refine ha.hasDerivWithinAt.congr_of_mem ?_ h
    intro x hx
    rw [tubeRamp,ite_eq_right (hd.trans_le (mem_Ici.mp hx)).not_ge,
      ite_eq_right (mem_Ici.mp hx).not_gt]
  rcases lt_trichotomy t 0 with h | h | h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((hl h.le).union (hm ⟨h.ge,h.le.trans hd.le⟩)).hasDerivAt
      (by rw [Iic_union_Icc_eq_Iic hd.le]; exact Iic_mem_nhds (h.trans_lt hd))
  rcases lt_trichotomy t δ with h' | h' | h'
  · exact (hm ⟨h.le,h'.le⟩).hasDerivAt (Icc_mem_nhds h h')
  · exact ((hm ⟨h.le,h'.le⟩).union (hr h'.ge)).hasDerivAt
      (by rw [Icc_union_Ici_eq_Ici hd.le]; exact Ici_mem_nhds h)
  · exact (hr h'.le).hasDerivAt (Ici_mem_nhds h')

theorem tube_ramp_c1 (hd : 0 < δ) : ContDiff ℝ 1 (tubeRamp δ) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (tube_ramp_diff hd t).differentiableAt,?_⟩
  have he : deriv (tubeRamp δ) = fun t => min (max (t / δ) 0) 1 := by
    funext t
    rw [(tube_ramp_diff hd t).deriv,tubeSlope]
    by_cases h : t ≤ 0
    · rw [ite_eq_left h,max_eq_right (div_nonpos_of_nonpos_of_nonneg h hd.le),min_eq_left zero_le_one]
    rw [ite_eq_right h,max_eq_left (div_nonneg (le_of_not_ge h) hd.le)]
  rw [he]
  exact ((continuous_id.div_const δ).max continuous_const).min continuous_const

theorem tube_ramp_bounds (hd : 0 < δ) (t : ℝ) :
    0 ≤ tubeSlope δ t ∧ tubeSlope δ t ≤ 1 ∧ 0 ≤ tubeRamp δ t ∧
      tubeRamp δ t ≤ t * tubeSlope δ t := by
  by_cases h : t ≤ 0
  · simp [tubeSlope,tubeRamp,h]
  have ht := lt_of_not_ge h
  rcases le_total t δ with h' | h'
  · obtain ⟨ha,hb⟩ := tube_middle hd (show t ∈ Icc 0 δ from ⟨ht.le,h'⟩)
    rw [ha,hb]
    refine ⟨by positivity,(div_le_one hd).mpr h',by positivity,?_⟩
    rw [← mul_div_assoc,← sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hd (by linarith only [hd])
  rw [tube_slope_one hd h',tubeRamp,ite_eq_right h,ite_eq_right h'.not_gt,mul_one]
  exact ⟨zero_le_one,le_rfl,by linarith only [hd,h'],sub_le_self _ (half_pos hd).le⟩

end RemovableSingularityLean.OneSidedCurvature
