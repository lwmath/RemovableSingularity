/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-!
# Smooth cutoff in the normalized radius

The cutoff rises from zero to one on the interval [1/2, 3/4].
At either endpoint the derivative vanishes by the extremum condition.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Real
open scoped ContDiff

/-- Smooth transition from radius one half to radius three quarters. -/
@[expose] noncomputable def fluxRadiusCut (r : ℝ) : ℝ :=
  Real.smoothTransition (4*r - 2)

theorem flux_radius_cut :
    ContDiff ℝ ∞ fluxRadiusCut ∧
    (∀ r, fluxRadiusCut r ∈ Icc (0 : ℝ) 1) ∧
    (∀ r : ℝ, r ≤ 1/2 → fluxRadiusCut r = 0) ∧
    (∀ r : ℝ, 3/4 ≤ r → fluxRadiusCut r = 1) ∧
    ∃ L : ℝ, 0 < L ∧ ∀ r : ℝ, |deriv fluxRadiusCut r| ≤ L := by
  have hc : ContDiff ℝ ∞ fluxRadiusCut :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hm (r) : fluxRadiusCut r ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have h₀ (r : ℝ) (hr : r ≤ 1/2) : fluxRadiusCut r = 0 :=
    smoothTransition.zero_of_nonpos (by linarith)
  have h₁ (r : ℝ) (hr : 3/4 ≤ r) : fluxRadiusCut r = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  refine ⟨hc, hm, h₀, h₁, ?_⟩
  have hd : Continuous (deriv fluxRadiusCut) :=
    (hc.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by decide)).continuous_deriv_one
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (1:ℝ)/2 ≤ 3/4 by norm_num)) hd.abs.continuousOn
  refine ⟨|deriv fluxRadiusCut x| + 1, add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one,
    fun r => ?_⟩
  refine le_add_of_le_of_nonneg ?_ zero_le_one
  by_cases hr : r ∈ Icc (1/2 : ℝ) (3/4)
  · exact hx hr
  have hz : deriv fluxRadiusCut r = 0 := by
    rcases le_total r (1/2) with h | h
    · apply IsLocalMin.deriv_eq_zero
      exact Eventually.of_forall fun y => (h₀ r h).trans_le (hm y).1
    have h' : 3/4 ≤ r := le_of_not_ge fun h' => hr ⟨h,h'⟩
    apply IsLocalMax.deriv_eq_zero
    exact Eventually.of_forall fun y => (hm y).2.trans_eq (h₁ r h').symm
  rw [hz, abs_zero]
  exact abs_nonneg _

theorem flux_radius_cut_deriv {r : ℝ} (hr : r ≤ 1/2) : deriv fluxRadiusCut r = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Eventually.of_forall fun y =>
    (flux_radius_cut.2.2.1 r hr).trans_le (flux_radius_cut.2.1 y).1

end RemovableSingularityLean.IntrinsicFlux
