/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassPacking
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Capped distance to the centers of the intrinsic tube

§4. A finite cap gives a real-valued distance on every component.
With no reachable center its value is the cap, including for the empty
set of centers.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology
open scoped ENNReal

local notation "E" => ENNReal.ofReal

/-- Intrinsic distance to the centers with a fixed cutoff radius. -/
@[expose] noncomputable def tubeCutDistance (S Z : Set E3) (R : ℝ) (x : E3) : ℝ :=
  (min (E R) (⨅ z : Z, intrinsicEDist S z x)).toReal

private theorem tube_cut_ofReal (S Z : Set E3) (R : ℝ) (x : E3) :
    E (tubeCutDistance S Z R x) = min (E R) (⨅ z : Z, intrinsicEDist S z x) :=
  ENNReal.ofReal_toReal (ne_of_lt (min_lt_of_left_lt ENNReal.ofReal_lt_top))

private theorem tube_cut_triangle (S Z : Set E3) (R : ℝ) (x y : E3) :
    E (tubeCutDistance S Z R x) ≤ intrinsicEDist S x y + E (tubeCutDistance S Z R y) := by
  rw [tube_cut_ofReal, tube_cut_ofReal, add_min, ENNReal.add_iInf]
  refine le_min ((min_le_left _ _).trans (le_add_of_nonneg_left bot_le)) (le_iInf fun z => ?_)
  rw [add_comm, intrinsicEDist_comm S x y]
  exact ((min_le_right _ _).trans (iInf_le _ z)).trans (intrinsicEDist_triangle S z y x)

private theorem tube_cut_edist (S Z : Set E3) (R : ℝ) (x y : E3) :
    edist (tubeCutDistance S Z R x) (tubeCutDistance S Z R y) ≤ intrinsicEDist S x y := by
  have hn (z : E3) : 0 ≤ tubeCutDistance S Z R z := ENNReal.toReal_nonneg
  rw [edist_dist, Real.dist_eq, abs_eq_max_neg, neg_sub, ENNReal.ofReal_max,
    ENNReal.ofReal_sub _ (hn y), ENNReal.ofReal_sub _ (hn x)]
  refine max_le (tsub_le_iff_right.mpr (tube_cut_triangle S Z R x y)) ?_
  rw [intrinsicEDist_comm]
  exact tsub_le_iff_right.mpr (tube_cut_triangle S Z R y x)

theorem tube_cut_distance {S Z : Set E3} {R : ℝ} (hR : 0 ≤ R) :
    (∀ x, tubeCutDistance S Z R x ∈ Icc 0 R) ∧
    (∀ x y, edist (tubeCutDistance S Z R x) (tubeCutDistance S Z R y) ≤ intrinsicEDist S x y) ∧
    (∀ {r : ℝ}, r ≤ R → ∀ x, tubeCutDistance S Z R x < r ↔
      ∃ z ∈ Z, intrinsicEDist S z x < E r) := by
  have hn (x : E3) : 0 ≤ tubeCutDistance S Z R x := ENNReal.toReal_nonneg
  refine ⟨fun x => ⟨hn x,?_⟩,tube_cut_edist S Z R,?_⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff hR, tube_cut_ofReal]
    exact min_le_left _ _
  intro r hr x
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hn x), tube_cut_ofReal, min_lt_iff,
    or_iff_right (not_lt.mpr (ENNReal.ofReal_le_ofReal hr)), iInf_lt_iff]
  exact ⟨fun ⟨z,hz⟩ => ⟨z,z.property,hz⟩,fun ⟨z,hz,h⟩ => ⟨⟨z,hz⟩,h⟩⟩

theorem tube_cut_distance_continuous {S Z : Set E3} {R : ℝ} (hs : embedded_surface S) :
    ContinuousOn (tubeCutDistance S Z R) S := by
  intro x hx
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t,_,ht,hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  filter_upwards [mass_intrinsic_near hs hx (ENNReal.ofReal_pos.mp ht)] with y hy
  rw [edist_comm]
  exact (tube_cut_edist S Z R x y).trans_lt (hy.trans hlt)

end RemovableSingularityLean.OneSidedCurvature
