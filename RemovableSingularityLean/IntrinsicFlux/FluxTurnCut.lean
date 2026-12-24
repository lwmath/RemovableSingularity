/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeCutDistance
public import RemovableSingularityLean.OneSidedCurvature.TubeCutLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A cutoff at a variable intrinsic radius

§5. In a relative neighborhood the radius stays above half
its central value. Compare two values of the cutoff after clearing
the denominator at the smaller cutoff value. This bounds the variation
without any upper bound on the ratio of distance to radius.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature
open scoped ENNReal NNReal Classical

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist

/-- Cut off at one quarter of the scaled radius. Set the value to zero
on components which do not meet the set of starts. -/
@[expose] noncomputable def fluxTurnCut (S Y : Set E3) (s : E3 → ℝ) (b : ℝ) (p : E3) : ℝ :=
  if ∃ z ∈ Y, D S z p < ⊤ then
    max 0 (min 1 (2 - 8*tubeCutDistance S Y 1 p / (b*s p)))
  else 0

private theorem flux_turn_cut_diff {x y u v s b r : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hu : s/2 ≤ u) (hv : s/2 ≤ v) (hr : 0 ≤ r) (hd : y-x ≤ r) (hl : u-v ≤ r) :
    max 0 (min 1 (2-8*x/(b*u))) - max 0 (min 1 (2-8*y/(b*v))) ≤ 20/(b*s)*r := by
  let a := max 0 (min 1 (2-8*x/(b*u)))
  let c := max 0 (min 1 (2-8*y/(b*v)))
  change a - c ≤ _
  rcases le_or_gt a c with hac|hac
  · exact (sub_nonpos.mpr hac).trans (by positivity)
  have hc : 0 ≤ c := le_max_left _ _
  have ha : a ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h₁ : a ≤ 2-8*x/(b*u) := by
    have h : 0 < min 1 (2-8*x/(b*u)) :=
      (lt_max_iff.mp (hc.trans_lt hac)).resolve_left (lt_irrefl _)
    exact max_le (h.le.trans (min_le_right _ _)) (min_le_right _ _)
  have h₂ : 2-8*y/(b*v) ≤ c :=
    (min_le_iff.mp (le_max_right _ _ : min 1 (2-8*y/(b*v)) ≤ c)).resolve_left
      (hac.trans_le ha).not_ge
  have hx := (div_le_iff₀ (mul_pos hb ((half_pos hs).trans_le hu))).mp (le_sub_comm.mp h₁)
  have hy := (le_div_iff₀ (mul_pos hb ((half_pos hs).trans_le hv))).mp (sub_le_comm.mp h₂)
  have h₃ : (2-a) * b * (u-v) ≤ 2*r := by
    have hc' := hc.trans hac.le
    have hb₀ : 0 ≤ (2-a) * b := mul_nonneg (by linarith only [ha]) hb.le
    refine (mul_le_mul_of_nonneg_left hl hb₀).trans (mul_le_mul_of_nonneg_right ?_ hr)
    linarith only [hb',mul_nonneg hc' hb.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hb hs)]
  linarith only [hx,hy,h₃,hd,mul_le_mul_of_nonneg_left hv (mul_nonneg (sub_nonneg.mpr hac.le) hb.le)]

theorem flux_turn_cut {S Y : Set E3} {s : E3 → ℝ} {b : ℝ} {p : E3}
    (hs : embedded_surface S) (hp : p ∈ S) (hsp : 0 < s p)
    (hb : 0 < b) (hb' : b ≤ 1/8)
    (hl : ∃ U ∈ 𝓝[S] p, ∀ x ∈ U, ∀ y ∈ U, edist (s x) (s y) ≤ D S x y) :
    let χ := fluxTurnCut S Y s b
    (∃ W ∈ 𝓝[S] p, LipschitzOnWith (80 / (b*s p)).toNNReal χ W) ∧
      ‖gapBaseGradient S χ p‖ ≤ 80 / (b*s p) := by
  intro χ
  obtain ⟨U,hU,hL⟩ := hl
  obtain ⟨V,hV,hD⟩ := tube_cut_local hs hp
  let W := {x | x ∈ U ∧ x ∈ V ∧ s p/2 ≤ s x}
  have hW : W ∈ 𝓝[S] p := by
    filter_upwards [hU,hV,mass_intrinsic_near hs hp (half_pos hsp)] with x hx hx' hnear
    refine ⟨hx,hx',?_⟩
    have h := (hL p (mem_of_mem_nhdsWithin hp hU) x hx).trans hnear.le
    rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff (half_pos hsp).le] at h
    linarith only [(abs_le.mp h).2]
  let C := 20 / (b*s p)
  have hc : 0 ≤ C := by unfold C; positivity
  have he : 4*C = 80 / (b*s p) := by unfold C; rw [← mul_div_assoc]; norm_num
  have hχ (x) (hx : x ∈ W) (y) (hy : y ∈ W) :
      edist (χ x) (χ y) ≤ E C * D S x y := by
    have hfin : D S x y ≠ ⊤ := (lt_of_le_of_lt (hD x hx.2.1 y hy.2.1) ENNReal.ofReal_lt_top).ne
    have he : (∃ z ∈ Y, D S z x < ⊤) ↔ ∃ z ∈ Y, D S z y < ⊤ := by
      constructor
      · rintro ⟨z,hz,hzx⟩
        exact ⟨z,hz,(intrinsicEDist_triangle S z x y).trans_lt
          (ENNReal.add_lt_top.mpr ⟨hzx,hfin.lt_top⟩)⟩
      rintro ⟨z,hz,hzy⟩
      exact ⟨z,hz,(intrinsicEDist_triangle S z y x).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hzy,(intrinsicEDist_comm S y x).trans_lt hfin.lt_top⟩)⟩
    unfold χ fluxTurnCut
    by_cases h : ∃ z ∈ Y, D S z x < ⊤
    case neg => simp [h,mt he.mpr h]
    rw [ite_eq_left h,ite_eq_left (he.mp h)]
    have hs' := hL x hx.1 y hy.1
    have hd := (tube_cut_distance (S := S) (Z := Y) zero_le_one).2.1 x y
    rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_iff_le_toReal hfin,abs_le] at hs' hd
    rw [edist_dist,Real.dist_eq,← ENNReal.ofReal_toReal hfin,← ENNReal.ofReal_mul hc,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc ENNReal.toReal_nonneg),abs_le]
    constructor
    · rw [neg_le,neg_sub]
      exact flux_turn_cut_diff hsp hb hb' hy.2.2 hx.2.2 ENNReal.toReal_nonneg hd.2
        (by linarith only [hs'.1])
    exact flux_turn_cut_diff hsp hb hb' hx.2.2 hy.2.2 ENNReal.toReal_nonneg
      (by linarith only [hd.1]) hs'.2
  rw [← he]
  constructor
  · refine ⟨W,hW,?_⟩
    intro x hx y hy
    refine (hχ x hx y hy).trans ((mul_le_mul_right (hD x hx.2.1 y hy.2.1) _).trans_eq ?_)
    rw [edist_dist,ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),← mul_assoc,
      ← ENNReal.ofReal_mul hc,mul_comm C]
    rfl
  refine tube_cut_gradient hs hp hc ?_
  filter_upwards [hW] with x hx
  rw [edist_comm]
  exact hχ p (mem_of_mem_nhdsWithin hp hW) x hx

end RemovableSingularityLean.IntrinsicFlux
