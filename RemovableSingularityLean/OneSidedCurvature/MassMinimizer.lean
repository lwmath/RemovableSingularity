/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinSurface
public import RemovableSingularityLean.OneSidedCurvature.MassPartition
import RemovableSingularityLean.LocalGeometry.TangentScale
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Minimizers inside the actual nearest-center cells

§2 and §4. The cell union contains the open intrinsic
ball of radius 2t about each center. A compact container for the union
therefore suffices to realize distances. The resulting path stays in
the same ranked cell, including points of the tie set.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry RemovalCriteria
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {S U K C : Set E3} {x z : E3} {rank : E3 → ℕ} {t : ℝ}

theorem mass_metric_chart (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hx : x ∈ S) :
    ∃ (u : Plane → ℝ) (D : Set Plane) (X : Plane → E3),
      IsMetricGraph u D X S ∧ X '' D ∈ 𝓝[S] x := by
  obtain ⟨r,hr,hru⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hp.1 hx))
  let L := min r 1
  have hl : 0 < L := lt_min hr one_pos
  have hk := hp.isCompact_inter (isCompact_closedBall x r) hru
  obtain ⟨w,_,hmax⟩ := hk.exists_isMaxOn ⟨x,hx,mem_closedBall_self hr.le⟩
    ((continuousOn_gapBaseCurvature hs).mono inter_subset_left)
  have hc := mul_nonneg hl.le (gapBaseCurvature_nonneg S w)
  have hsub (y) (hy : y ∈ S) (hd : intrinsicEDist S x y < ENNReal.ofReal L) :
      y ∈ S ∩ closedBall x r := by
    refine ⟨hy,?_⟩
    rw [mem_closedBall,dist_comm,← ENNReal.ofReal_le_ofReal_iff hr.le,← edist_dist]
    exact (edist_le_intrinsicEDist S x y).trans
      (hd.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  obtain ⟨i,u,ht⟩ := exists_uniform_tangent_disk hs hx hk inter_subset_left hl
    (min_le_right _ _) hc hsub
    (fun y hy hd => mul_le_mul_of_nonneg_left (hmax (hsub y hy hd)) hl.le)
  obtain ⟨hn,hi,h0,_,hu,_,_,_,_,_,hg,_⟩ := ht
  have hzero := (hg 0 (mem_ball_self (mul_pos (tangentFraction_pos hc) hl))).2.2.2.1
  refine ⟨u,_,_,isMetricGraph_of_frame isOpen_ball hu hn hi
    (o := x) (fun a ha => (hg a ha).1),?_⟩
  simp only [tangentGraph,h0,map_zero,zero_smul,add_zero] at hzero
  exact hzero

/-- Each cell point is reached by an intrinsically minimizing segment,
without requiring the full cell to be contained in one graph chart. -/
theorem mass_cell_minimizer (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hc : C.Finite) (hz : z ∈ C)
    (hsub : ∀ w ∈ C, massCell S C rank t w ⊆ S ∩ K)
    (hx : x ∈ massCell S C rank t z) :
    ∃ (T : ℝ) (γ : ℝ → E3), 0 ≤ T ∧ T < 2 * t ∧
      γ 0 = z ∧ γ T = x ∧ MapsTo γ (Icc 0 T) (massCell S C rank t z) ∧
      LipschitzOnWith 1 γ (Icc 0 T) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
        intrinsicEDist S (γ a) (γ b) = ENNReal.ofReal (b - a)) ∧
      (0 < T → IsLocallyUnitGeodesic S γ T) := by
  let T := (intrinsicEDist S z x).toReal
  have ht : 0 ≤ T := ENNReal.toReal_nonneg
  have he : intrinsicEDist S z x = ENNReal.ofReal T :=
    (ENNReal.ofReal_toReal (hx.2.1.trans ENNReal.ofReal_lt_top).ne).symm
  have hlt : T < 2 * t :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp (he.symm.trans_lt hx.2.1)
  have hball (y) (hy : y ∈ S) (hd : intrinsicEDist S z y < ENNReal.ofReal (2 * t)) :
      y ∈ S ∩ K := by
    obtain ⟨w,hw,hmem⟩ := massCell_cover hc hy hz ((intrinsicEDist_comm S y z).trans_lt hd) rank
    exact hsub w hw hmem
  obtain ⟨γ,h0,hT,hm,hl,hd,hgeo⟩ := exists_minimizing_surface_geodesic
    (hp.isCompact_inter hk hku) inter_subset_left hball
    (fun _ hw => mass_metric_chart hs hp ho hw.1) ht hlt he
  refine ⟨T,γ,ht,hlt,h0,hT,?_,hl,hd,hgeo⟩
  intro u hu
  have hlft := hd 0 u le_rfl hu.1 hu.2
  have hrgt := hd u T hu.1 hu.2 le_rfl
  rw [h0,sub_zero] at hlft
  rw [hT] at hrgt
  apply massCell_intermediate hx (hm hu).1
  rw [he,hlft,hrgt,← ENNReal.ofReal_add hu.1 (sub_nonneg.mpr hu.2),add_sub_cancel]

end RemovableSingularityLean.OneSidedCurvature
