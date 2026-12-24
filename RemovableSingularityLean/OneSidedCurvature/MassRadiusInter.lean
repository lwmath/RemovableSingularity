/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.Foundations.Variation
import RemovableSingularityLean.LocalGeometry.LogGapGeometricField

/-!
# Restriction of a capped intrinsic radius

§6. Restricting the patch does not change the radius
if the cap fits in the ambient window. Every path shorter than the
cap stays in that window. Use one local defining equation for both
curvature norms, irrespective of the selected normals.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

variable {S U : Set E3} {x y : E3} {d : ℝ}

theorem mass_curvature_inter (hs : embedded_surface S) (ho : IsOpen U) (hy : y ∈ S ∩ U) :
    gapBaseCurvature (S ∩ U) y = gapBaseCurvature S y := by
  obtain ⟨f,hf⟩ := hs y hy.1
  have he : S =ᶠ[𝓝 y] S ∩ U := by
    filter_upwards [ho.mem_nhds hy.2] with z hz
    exact ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩
  rw [(gap_base_norms (hs.inter_open ho) hy
    (gapGeometricEnergy_eq_localNormal hy (hf.congr he))).1,
    (gap_base_norms hs hy.1 (gapGeometricEnergy_eq_localNormal hy.1 hf)).1]
  simp only [gapTangentialCurvature,gapTangentialShape,fderivWithin_inter (ho.mem_nhds hy.2)]

theorem mass_distance_inter (hball : ball x d ⊆ U) (h : intrinsicEDist S x y < E d) :
    intrinsicEDist (S ∩ U) x y ≤ intrinsicEDist S x y := by
  by_contra! hlt
  have hex := lt_min h hlt
  unfold intrinsicEDist at hex
  obtain ⟨γ,hγ⟩ := iInf_lt_iff.mp hex
  obtain ⟨hmap,hshort⟩ := iInf_lt_iff.mp hγ
  obtain ⟨hcap,hdist⟩ := lt_min_iff.mp hshort
  have hU : range γ ⊆ S ∩ U := by
    rintro z ⟨t,rfl⟩
    refine ⟨hmap (mem_range_self t),hball ?_⟩
    have he := (eVariationOn.edist_le γ.extend t.property
      (left_mem_Icc.mpr zero_le_one)).trans_lt hcap
    rw [γ.extend_zero,γ.extend_apply t.property,edist_dist,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at he
    exact mem_ball.mpr he
  exact hdist.not_ge (iInf₂_le_of_le γ hU le_rfl)

theorem cappedRadius_inter (hs : embedded_surface S) (ho : IsOpen U) (hball : ball x d ⊆ U) :
    cappedRadius (S ∩ U) d x = cappedRadius S d x := by
  unfold cappedRadius
  congr 1
  apply le_antisymm
  · refine le_min (min_le_left _ _) (le_iInf₂ fun z hz => ?_)
    by_cases h : intrinsicEDist S x z < E d
    · have he := (edist_le_intrinsicEDist _ _ _).trans_lt h
      rw [edist_dist,dist_comm,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at he
      have hz' : z ∈ S ∩ U := ⟨hz,hball (mem_ball.mpr he)⟩
      refine (min_le_right _ _).trans (iInf₂_le_of_le z hz' ?_)
      rw [mass_curvature_inter hs ho hz']
      exact add_le_add (mass_distance_inter hball h) le_rfl
    exact (min_le_left _ _).trans ((le_of_not_gt h).trans (le_add_of_nonneg_right bot_le))
  refine min_le_min le_rfl (le_iInf₂ fun z hz => iInf₂_le_of_le z hz.1 ?_)
  rw [mass_curvature_inter hs ho hz]
  refine add_le_add ?_ le_rfl
  exact le_iInf₂ fun γ hγ => iInf₂_le_of_le γ (hγ.trans inter_subset_left) le_rfl

end RemovableSingularityLean.OneSidedCurvature
