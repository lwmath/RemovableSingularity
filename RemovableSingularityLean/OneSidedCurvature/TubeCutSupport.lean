/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeCutLocal
public import Mathlib.Topology.Algebra.Support
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.NormNum

/-!
# Admissibility of compactly supported intrinsic cutoffs

§4. A compact neighborhood of the relative support carries a
uniform Lipschitz bound in the ambient distance. A pair joining the
support to the exterior of that neighborhood has a positive minimum
separation, so the bound on the function controls these pairs too.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal NNReal

private theorem tube_cut_compact {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {f : X → ℝ} (hk : HasCompactSupport f) (hf : LocallyLipschitz f) :
    ∃ b, LipschitzWith b f := by
  obtain ⟨r,hr,hk'⟩ := hk.isCompact.exists_isCompact_cthickening
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk'
    hf.locallyLipschitzOn
  obtain ⟨M,hM⟩ := hk.isCompact.exists_bound_of_continuousOn hf.continuous.continuousOn
  let b := max L (M / r).toNNReal
  have hb : M / r ≤ (b : ℝ) :=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  have hnear (x : X) (hx : f x ≠ 0) (y : X) : dist (f x) (f y) ≤ (b : ℝ) * dist x y := by
    have hx' := subset_tsupport f hx
    by_cases hy : y ∈ cthickening r (tsupport f)
    · exact (hL.weaken (le_max_left L (M / r).toNNReal)).dist_le_mul x
        (self_subset_cthickening _ hx') y hy
    have hz : f y = 0 := by
      by_contra h
      exact hy (self_subset_cthickening _ (subset_tsupport f h))
    have hd : r ≤ dist x y := by
      rw [dist_comm]
      exact le_of_not_ge fun h => hy (mem_cthickening_of_dist_le y x r _ hx' h)
    rw [hz,dist_zero_right]
    exact (hM x hx').trans (((div_le_iff₀ hr).mp hb).trans
      (mul_le_mul_of_nonneg_left hd b.coe_nonneg))
  refine ⟨b,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hx : f x = 0
  · by_cases hy : f y = 0
    · rw [hx,hy,dist_self]
      exact mul_nonneg b.coe_nonneg dist_nonneg
    rw [dist_comm,dist_comm x y]
    exact hnear y hy x
  exact hnear x hx y

/-- A cutoff satisfying an intrinsic Lipschitz estimate and vanishing
outside a compact part of the surface is an admissible relative test. -/
theorem tube_cut_support {S K : Set E3} {u : E3 → ℝ} {C : ℝ}
    (hs : embedded_surface S) (hk : IsCompact K) (hks : K ⊆ S)
    (hoff : ∀ x ∈ S, x ∉ K → u x = 0)
    (h : ∀ x ∈ S, ∀ y ∈ S, edist (u x) (u y) ≤ ENNReal.ofReal C * intrinsicEDist S x y) :
    (∃ b, LipschitzOnWith b u S) ∧ HasCompactSupport (S.domRestrict u) := by
  have hK : IsCompact ((Subtype.val : S → E3) ⁻¹' K) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
    · exact hk
    · exact fun x hx => ⟨⟨x,hks hx⟩,rfl⟩
  have hu : HasCompactSupport (S.domRestrict u) := by
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
    exact by_contra fun h' => hx (hoff x x.property h')
  have hl : LocallyLipschitzOn S u := by
    intro x hx
    obtain ⟨W,hW,hw⟩ := tube_cut_local hs hx
    refine ⟨C.toNNReal * 4,S ∩ W,inter_mem self_mem_nhdsWithin hW,?_⟩
    intro y hy z hz
    refine (h y hy.1 z hz.1).trans ((mul_le_mul_right (hw y hy.2 z hz.2) _).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),edist_dist,ENNReal.coe_mul,
      ENNReal.ofReal_ofNat,ENNReal.coe_ofNat,mul_assoc]
    rfl
  let : LocallyCompactSpace S := locallyCompactSpace_gap_surface hs
  obtain ⟨b,hb⟩ := tube_cut_compact hu hl.restrict
  exact ⟨⟨b,lipschitzOnWith_iff_restrict.mpr hb⟩,hu⟩

end RemovableSingularityLean.OneSidedCurvature
