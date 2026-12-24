/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
public import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Finiteness

/-!
# Selecting a curvature center in the small-radius set

§4. Approximate the infimum defining the capped radius
within a small fraction of the least reciprocal curvature on the
compact working window. This selects a center with controlled curvature
on its own intrinsic scale without assuming that a minimizing path exists.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria
open scoped ENNReal

variable {S U : Set E3} {x : E3} {d t : ℝ}

local notation "κ" => gapBaseCurvature S

private theorem select_reciprocal {Q A : ℝ} (hQ : 4 ≤ Q) (hA : 0 ≤ A)
    (h : 7 / 8 * (1 / (1 + Q)) ≤ 1 / (8 * Q) + 1 / (1 + A)) :
    A ≤ 2 * Q := by
  have hp : 0 < Q := by linarith
  have hl : 1 / (2 * Q) + 1 / (8 * Q) ≤ 7 / 8 * (1 / (1 + Q)) := by
    field_simp
    linarith
  have hle : 1 / (2 * Q) ≤ 1 / (1 + A) := by linarith only [h,hl]
  have h' := (one_div_le_one_div (by positivity : 0 < 2 * Q)
    (by positivity : 0 < 1 + A)).mp hle
  linarith

theorem mass_curvature_center (hs : embedded_surface S) (hp : proper_in S U)
    (hx : x ∈ S) (hw : closedBall x t ⊆ U) (ht : 0 < t) (hd : t ≤ d)
    (ht' : t ≤ 1 / 5) (hr : cappedRadius S d x < t) :
    ∃ z ∈ S, intrinsicEDist S x z < ENNReal.ofReal t ∧
      1 / (2 * t) < κ z ∧ ∀ y ∈ S,
        intrinsicEDist S z y ≤ ENNReal.ofReal (1 / (8 * κ z)) → κ y ≤ 2 * κ z := by
  let R := cappedRadius S d x
  have hR : 0 < R := cappedRadius_pos hs (ht.trans_le hd) hx
  have hc := hp.isCompact_inter (isCompact_closedBall x t) hw
  obtain ⟨w,_,hmax⟩ := hc.exists_isMaxOn
    ⟨x,hx,mem_closedBall_self ht.le⟩ ((continuousOn_gapBaseCurvature hs).mono inter_subset_left)
  have hn (y : E3) : 0 < 1 + κ y := add_pos_of_pos_of_nonneg one_pos (gapBaseCurvature_nonneg S y)
  let ε := min ((t - R) / 2) (1 / (1 + κ w) / 8)
  have he : 0 < ε := lt_min (half_pos (sub_pos.mpr hr)) (by have := hn w; positivity)
  have hsmall : R + ε < t := by
    have h₁ : ε ≤ (t - R) / 2 := min_le_left _ _
    linarith only [h₁,show R < t from hr]
  have hi : ENNReal.ofReal R < ENNReal.ofReal (R + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (add_pos hR he)).mpr (lt_add_of_pos_right _ he)
  rw [show R = cappedRadius S d x from rfl, ofReal_cappedRadius, min_lt_iff] at hi
  obtain ⟨z,hz⟩ := iInf_lt_iff.mp
    (hi.resolve_left (not_lt.mpr (ENNReal.ofReal_le_ofReal (hsmall.le.trans hd))))
  obtain ⟨hz,hz'⟩ := iInf_lt_iff.mp hz
  have hzt := hz'.trans ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hsmall)
  have hdist := (le_add_of_nonneg_right bot_le).trans_lt hzt
  have hq : 1 / (1 + κ z) < t :=
    (ENNReal.ofReal_lt_ofReal_iff ht).mp ((le_add_of_nonneg_left bot_le).trans_lt hzt)
  have hq' := (div_lt_iff₀ (hn z)).mp hq
  have hQ : 4 ≤ κ z := by
    nlinarith only [hq',mul_le_mul_of_nonneg_right ht' (hn z).le]
  refine ⟨z,hz,hdist,(div_lt_iff₀ (by positivity : 0 < 2 * t)).mpr (by nlinarith),?_⟩
  have hzball : z ∈ closedBall x t := by
    rw [mem_closedBall, dist_comm]
    have h := (edist_le_intrinsicEDist S x z).trans_lt hdist
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff ht] at h
    exact h.le
  have hez : ε ≤ 1 / (1 + κ z) / 8 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (one_div_le_one_div_of_le (hn z) (add_le_add_right (hmax ⟨hz,hzball⟩) _)) (by norm_num))
  intro y hy hyd
  have hzy := (ofReal_cappedRadius_le hy d x).trans
    (add_le_add_left ((intrinsicEDist_triangle S x z y).trans (add_le_add_right hyd _)) _)
  have hfin := ne_of_lt (hdist.trans ENNReal.ofReal_lt_top)
  have hQpos : 0 < κ z := by linarith
  have h₂ := ENNReal.toReal_mono (by finiteness) hzy
  rw [ENNReal.toReal_ofReal hR.le, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add hfin (by finiteness),
    ENNReal.toReal_ofReal (one_div_pos.mpr (hn y)).le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (8 * κ z))] at h₂
  have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz'.le
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (one_div_pos.mpr (hn z)).le,
    ENNReal.toReal_ofReal (add_pos hR he).le] at h₁
  apply select_reciprocal hQ (gapBaseCurvature_nonneg _ _)
  linarith only [h₁,h₂,hez]

end RemovableSingularityLean.OneSidedCurvature
