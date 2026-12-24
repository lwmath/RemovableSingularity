/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassPacking
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Linear transitions in separated annuli

§4. A drop of size a on [r,2r] has slope bounded
by a/r on the closed interval. Away from the interval the function
is locally constant. The gaps between consecutive transitions will
keep the closed intervals disjoint.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

/-- A single transition with prescribed drop. -/
@[expose] noncomputable def tubeCutRamp (r a s : ℝ) : ℝ :=
  a * min (max ((2 * r - s) / r) 0) 1

theorem tube_cut_ramp {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    (∀ s, tubeCutRamp r a s ∈ Icc 0 a) ∧
    (∀ s, s ≤ r → tubeCutRamp r a s = a) ∧
    (∀ s, 2 * r ≤ s → tubeCutRamp r a s = 0) ∧
    (∀ s t, |tubeCutRamp r a s - tubeCutRamp r a t| ≤ a / r * |s - t|) ∧
    ∀ s, s ∉ Icc r (2 * r) → ∀ᶠ t in 𝓝 s, tubeCutRamp r a t = tubeCutRamp r a s := by
  have h₁ (s) (hs : s ≤ r) : tubeCutRamp r a s = a := by
    have hu : 1 ≤ (2 * r - s) / r := (le_div_iff₀ hr).mpr (by linarith only [hs])
    rw [tubeCutRamp,min_eq_right (hu.trans (le_max_left _ _)),mul_one]
  have h₀ (s) (hs : 2 * r ≤ s) : tubeCutRamp r a s = 0 := by
    have hu : (2 * r - s) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hr.le
    rw [tubeCutRamp,max_eq_right hu,min_eq_left zero_le_one,mul_zero]
  refine ⟨fun s => ⟨mul_nonneg ha (le_min (le_max_right _ _) zero_le_one),
    mul_le_of_le_one_right ha (min_le_right _ _)⟩,h₁,h₀,?_,?_⟩
  · intro s t
    rw [tubeCutRamp,tubeCutRamp,← mul_sub,abs_mul,abs_of_nonneg ha,div_mul_eq_mul_div,
      mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max _ _ _ _).trans ?_) ha
    rw [sub_self,abs_zero]
    refine max_le ((abs_max_sub_max_le_abs _ _ _).trans ?_) (by positivity)
    rw [← sub_div,show 2 * r - s - (2 * r - t) = t - s by ring,abs_div,
      abs_of_pos hr,abs_sub_comm t s]
  · intro s hs
    rcases not_and_or.mp (show ¬(r ≤ s ∧ s ≤ 2 * r) from hs) with hl | hu
    · filter_upwards [gt_mem_nhds (lt_of_not_ge hl)] with t ht
      exact (h₁ t (le_of_lt ht)).trans (h₁ s (lt_of_not_ge hl).le).symm
    · filter_upwards [lt_mem_nhds (lt_of_not_ge hu)] with t ht
      exact (h₀ t (le_of_lt ht)).trans (h₀ s (lt_of_not_ge hu).le).symm


end RemovableSingularityLean.OneSidedCurvature
