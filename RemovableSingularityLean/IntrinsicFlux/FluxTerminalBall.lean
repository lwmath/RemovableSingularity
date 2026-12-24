/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
public import RemovableSingularityLean.OneSidedCurvature.Radius
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith

/-!
# Curvature on a terminal segment of a shifted ray

§5. At every point of the terminal segment the intrinsic
ball used for the curvature supremum contains the endpoint. The same
ball lies within half the capped radius, so the supremum is finite.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

/-- The curvature supremum on the open intrinsic ball of radius a times the shifted distance. -/
@[expose] noncomputable def fluxCurvatureStar (S : Set E3) (s : E3 → ℝ) (a : ℝ) (x : E3) : ℝ :=
  sSup (gapBaseCurvature S '' {y ∈ S | D S x y < E (a * s x)})

theorem flux_terminal_ball {S : Set E3} {γ V : ℝ → E3} {s : E3 → ℝ} {l T d a b : ℝ}
    (hs : embedded_surface S) (hd : 0 < d) (hγ : ∀ t ∈ Icc 0 T, MassUnitAt S γ V t)
    (hl : 0 < l) (ht : 2 * l ≤ T) (he : ∀ t ∈ Icc l T, s (γ t) = l + t)
    (hc : ∀ t ∈ Icc l T, l + t ≤ 5 / 4 * R S d (γ t))
    (ha : a ∈ Ioc 0 (1 / 4)) (hb : b ∈ Ioc 0 (a / 4)) :
    (l + T) * gapBaseCurvature S (γ T) ≤ 2 ∧
      ∀ t ∈ Icc (T - b * (l + T)) T, gapBaseCurvature S (γ T) ≤ fluxCurvatureStar S s a (γ t) := by
  have hT : l ≤ T := by linarith only [ht, hl]
  have hpos := add_pos hl (hl.trans_le hT)
  have hx := (hγ T (right_mem_Icc.mpr (hl.le.trans hT))).1
  constructor
  · have hn := RemovalCriteria.gapBaseCurvature_nonneg S (γ T)
    have hden := add_pos_of_pos_of_nonneg zero_lt_one hn
    have hr := (le_div_iff₀ hden).mp (cappedRadius_le_reciprocal hx d)
    linarith only [mul_le_mul_of_nonneg_right (hc T (right_mem_Icc.mpr hT)) hn,
      hr, cappedRadius_pos hs hd hx]
  intro t h
  have hshort := mul_le_mul_of_nonneg_right
    (show b ≤ 1 / 16 by linarith only [hb.2, ha.2]) hpos.le
  have hi : t ∈ Icc l T := ⟨by linarith only [h.1, hshort, ht, hl], h.2⟩
  have ht0 := hl.trans_le hi.1
  have hy := (hγ t ⟨ht0.le, h.2⟩).1
  have hnear : T - t < a * s (γ t) := by
    rw [he t hi]
    have hlt : (l + T) / 4 < l + t := by linarith only [h.1, hshort, hpos]
    linarith only [h.1, mul_le_mul_of_nonneg_right hb.2 hpos.le, mul_lt_mul_of_pos_left hlt ha.1]
  have hdist : D S (γ t) (γ T) < E (a * s (γ t)) := by
    have hu := mass_unit_distance (γ := fun r => γ (r - -t)) (V := fun r => V (r - -t))
      (sub_nonneg.mpr h.2) (fun u hu => MassUnitAt.shift (hγ _ ⟨by linarith only [hu.1, ht0],
        by linarith only [hu.2]⟩))
    simp only [sub_neg_eq_add, zero_add, sub_add_cancel] at hu
    exact hu.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr h.2)).mpr hnear)
  have hhalf : a * s (γ t) ≤ R S d (γ t) / 2 := by
    rw [he t hi]
    exact (mul_le_mul ha.2 (hc t hi) (add_pos hl ht0).le (by norm_num)).trans
      (by linarith only [cappedRadius_pos hs hd hy])
  unfold fluxCurvatureStar
  refine le_csSup ⟨2 / R S d (γ t), ?_⟩ ⟨γ T, ⟨hx, hdist⟩, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact gapBaseCurvature_le_of_intrinsicEDist_le_half hs hd hy hz.1
    (hz.2.le.trans (ENNReal.ofReal_le_ofReal hhalf))

end RemovableSingularityLean.IntrinsicFlux
