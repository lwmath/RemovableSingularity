/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Closed subsegments inside a nearest-center cell

§4. Intersect the interval of minimizing radii with the
actual cell. The subsegment up to the evaluation radius is in the cell
by the triangle inequality. If it is short, use the whole core instead.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set LocalGeometry
open scoped ENNReal

variable {S C : Set E3} {rank : E3 → ℕ} {t c : ℝ} {z : E3}
  {J : Set ℝ} {γ : ℝ → E3}

local notation "δ" => intrinsicEDist S
local notation "κ" => gapBaseCurvature S

theorem mass_section (ht : 0 < t) (hc : 0 < c) (hc' : c ≤ 1 / 8)
    (hq : 1 / (2 * t) < κ z)
    (hcore : ∀ y ∈ S, δ z y ≤ ENNReal.ofReal (1 / (8 * κ z)) →
      y ∈ massCell S C rank t z ∧ κ y ≤ 2 * κ z)
    (hmin : ∀ y ∈ S, δ z y ≤ ENNReal.ofReal (c / κ z) → κ z / 2 ≤ κ y)
    (hj : Ioc 0 (c / κ z) ⊆ J)
    (hray : ∀ v ∈ J, 0 < v ∧ Ioc 0 v ⊆ J ∧ ∀ u ∈ Icc 0 v,
      γ u ∈ S ∧ δ z (γ u) = ENNReal.ofReal u ∧ δ z (γ v) = δ z (γ u) + δ (γ u) (γ v))
    {r : ℝ} (hr : r ∈ J ∩ γ ⁻¹' massCell S C rank t z) :
    ∃ R : ℝ, r ∈ Ioc 0 R ∧ Ioc 0 R ⊆ J ∩ γ ⁻¹' massCell S C rank t z ∧
      R ∈ J ∧ R ≤ 2 * t ∧ c / κ z ≤ R ∧
      MapsTo γ (Icc 0 R) (massCell S C rank t z) ∧
      ∀ u ∈ Icc 0 (c / κ z), κ z / 2 ≤ κ (γ u) ∧ κ (γ u) ≤ 2 * κ z := by
  have hq₀ : 0 < κ z := lt_trans (by positivity) hq
  have hpos := div_pos hc hq₀
  have hj' := hj (right_mem_Ioc.mpr hpos)
  have hcq : c / κ z ≤ 1 / (8 * κ z) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hc' hq₀.le
  have hmem (u) (hu : u ∈ Icc 0 (c / κ z)) :
      γ u ∈ massCell S C rank t z ∧ κ z / 2 ≤ κ (γ u) ∧ κ (γ u) ≤ 2 * κ z := by
    obtain ⟨hs,he,_⟩ := (hray _ hj').2.2 u hu
    have hd := he.le.trans (ENNReal.ofReal_le_ofReal hu.2)
    obtain ⟨hm,hk⟩ := hcore _ hs (hd.trans (ENNReal.ofReal_le_ofReal hcq))
    exact ⟨hm,hmin _ hs hd,hk⟩
  let R := max r (c / κ z)
  have hR : R ∈ J ∩ γ ⁻¹' massCell S C rank t z := by
    rcases le_total r (c / κ z) with h | h
    · rw [show R = _ from max_eq_right h]
      exact ⟨hj',(hmem _ (right_mem_Icc.mpr hpos.le)).1⟩
    · rwa [show R = _ from max_eq_left h]
  obtain ⟨hR₀,hsub,hpath⟩ := hray R hR.1
  have hR' : γ R ∈ massCell S C rank t z := hR.2
  have hmap : MapsTo γ (Icc 0 R) (massCell S C rank t z) := by
    intro u hu
    obtain ⟨hs,_,he⟩ := hpath u hu
    exact massCell_intermediate hR' hs he
  have hlen := (hpath R (right_mem_Icc.mpr hR₀.le)).2.1.symm.trans_lt hR'.2.1
  refine ⟨R,⟨(hray r hr.1).1,le_max_left _ _⟩,fun u hu => ⟨hsub hu,hmap (Ioc_subset_Icc_self hu)⟩,
    hR.1,?_,le_max_right _ _,hmap,fun u hu => (hmem u hu).2⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlen).le

end RemovableSingularityLean.OneSidedCurvature
