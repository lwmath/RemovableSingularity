/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CenterShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Centering the actual comparison family

§3. Start with the unshifted stationary graphs for zero
boundary height. The base points lie in the quarter-ball, while the equation evaluates
the integrand at the corresponding points on the graphs.
The direction, the dilation and the integrand do not change.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus
open RemovalCriteria

local notation "B" => ball (0 : E3) (1 / 4)
local notation "D" => Set.ofPred (fun d : E3 => 1 / 2 < ‖d‖)
local notation "I" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "J" => Ioo (-(1 / 2 : ℝ)) (1 / 2)
local notation "P" => (E3 × E3) × ℝ

local notation "π₂" => ContinuousLinearMap.snd ℝ (E3 × E3) ℝ

theorem center_stationary_disks {η : ℝ} (hη : 0 < η) {F : E3 → E3 → ℝ} {W : P → ℝ}
    (hW : ∀ p ∈ B ×ˢ D, ∀ s ∈ Icc (-3 / 4 : ℝ) (3 / 4), let q := (p,s)
      ContDiffAt ℝ 1 W q ∧ ‖fderiv ℝ W q - π₂‖ ≤ 1 / 8 ∧ |W q - s| < 1 / 8 ∧
      ContDiffAt ℝ 1 (diskSpatial W) q ∧ ‖diskSpatial W q‖ < η / 2 ∧
      ‖fderiv ℝ (diskSpatial W) q‖ < η / 2)
    (hgraph : ∀ d, ‖d‖ = 1 → ∀ s ∈ Ioo (-1 : ℝ) 1,
      (∀ y : E3, ∀ c : ℝ, W ((y + c • d,d),s) = W ((y,d),s)) ∧
      ∀ x ∈ B, ContDiffAt ℝ 2 (fun z => W ((z,d),s)) x ∧
        graphEquationAt F (diskLeaf W d s) d (leafPoint (diskLeaf W d s) d x)) :
    ∃ V : P → ℝ,
      (∀ d ∈ D, V ((0,d),0) = 0) ∧
      (∀ p ∈ B ×ˢ D, ∀ s ∈ I, let q := (p,s)
        ContDiffAt ℝ 1 V q ∧ ‖fderiv ℝ V q‖ ≤ 2 ∧
        fderiv ℝ V q (0,1) ∈ Icc (1 / 2) (5 / 4) ∧ |V q - s| < 1 / 4 ∧
        ContDiffAt ℝ 1 (diskSpatial V) q ∧ ‖diskSpatial V q‖ < η ∧
        ‖fderiv ℝ (diskSpatial V) q‖ < η) ∧
      (∀ d, ‖d‖ = 1 → ∀ s ∈ J,
        (∀ y : E3, ∀ c : ℝ, V ((y + c • d,d),s) = V ((y,d),s)) ∧
        ∀ x ∈ B, ContDiffAt ℝ 2 (fun z => V ((z,d),s)) x ∧
          graphEquationAt F (diskLeaf V d s) d (leafPoint (diskLeaf V d s) d x)) := by
  have hD : IsOpen D := isOpen_lt continuous_const continuous_norm
  obtain ⟨α, ha, h0, hV⟩ := center_disk_family (W := W) hD (by
    intro p hp t ht
    obtain ⟨hc, hd, he, _⟩ := hW p hp t (by rwa [neg_div])
    exact ⟨hc, lt_of_lt_of_le (by norm_num) (disk_speed_of_close hd).1, he⟩)
  have hc (d) (hd : d ∈ D) : W ((0,d),α d) = 0 := by
    simpa only [zero_add] using h0 d hd
  have hdα (d) (hd : d ∈ D) : ‖fderiv ℝ α d‖ ≤ 1 / 8 := by
    have hh := abs_lt.mp (ha d hd).2
    have hm : α d ∈ Icc (-3 / 4 : ℝ) (3 / 4) := by constructor <;> linarith
    obtain ⟨hu, he, _⟩ := hW (0,d) ⟨mem_ball_self (by norm_num),hd⟩ _ hm
    exact disk_center_derivative (ha d hd).1 hu he
      (Filter.mem_of_superset (hD.mem_nhds hd) hc)
  have hshift (d) (hd : d ∈ D) (s) (hs : s ∈ I) : s + α d ∈ Icc (-3 / 4 : ℝ) (3 / 4) := by
    have hh := abs_lt.mp (ha d hd).2
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨fun p => W (p.1,p.2 + α p.1.2), h0, ?_, ?_⟩
  · intro p hp s hs q
    obtain ⟨hu, hd, _, hg, h₁, h₂⟩ :=
      hW p hp _ (hshift p.2 hp.2 s hs)
    obtain ⟨hv, _, he⟩ := hV p hp s hs
    obtain ⟨hn, ht, hgc, hgn⟩ :=
      disk_shift_bounds (q := q) (ha _ hp.2).1 (hdα _ hp.2) hu hd hg h₂
    exact ⟨hv, hn, ht, he, hgc, h₁.trans (half_lt_self hη), hgn⟩
  · intro d hd s hs
    have hmem : d ∈ D := show 1 / 2 < ‖d‖ by rw [hd]; norm_num
    have hlabel := hshift d hmem s (Ioo_subset_Icc_self hs)
    exact hgraph d hd (s + α d) (by constructor <;> linarith [hlabel.1, hlabel.2])

end RemovableSingularityLean.FiniteGenus
