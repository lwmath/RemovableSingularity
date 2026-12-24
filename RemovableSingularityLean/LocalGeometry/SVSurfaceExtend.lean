/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVAtlas
import RemovableSingularityLean.LocalGeometry.SVSmooth
import RemovableSingularityLean.LocalGeometry.SVExtend
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Exact ambient extension of a compact normal speed

§2. Localize the speed on its compact relative support
before extending the normal fields. The resulting ambient field
agrees with the prescribed normal velocity on the entire surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped Manifold ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {M W : Set E3} {N : E3 → E3} {u : E3 → ℝ}

private theorem sv_extend_piece (ho : IsOpen W) (hm : M ⊆ W) (p : SVPatch M N)
    (hu : ContDiff ℝ 1 u) (ht : tsupport u ⊆ p.O) :
    ∃ Y : E3 → E3, ContDiff ℝ 1 Y ∧ tsupport Y ⊆ W ∧ ∀ y ∈ M, Y y = u y • N y := by
  obtain ⟨v,hd,hk,hv,he⟩ := sv_pull_weight p hu ht
  have hc : ContDiff ℝ 1 v := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases h : x ∈ tsupport v
    · exact hd x (ball_subset_closedBall (hv h))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp h)
  have hx : p.X '' ball 0 p.r ⊆ W ∩ p.O := by
    rw [← p.hiso]
    exact inter_subset_inter hm (Subset.refl _)
  obtain ⟨Y, hY, hYt, hYv⟩ :=
    sv_extend p.hc p.hN p.hQ p.hinv (ho.inter p.ho) hx hc hk hv
  refine ⟨Y,hY,hYt.trans inter_subset_left,fun y hy => ?_⟩
  by_cases h : y ∈ p.O
  · obtain ⟨x, hx', rfl⟩ := show y ∈ p.X '' ball 0 p.r from p.hiso ▸ ⟨hy,h⟩
    rw [hYv x (ball_subset_closedBall hx'), (he x hx').1]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport Y from fun hy' => h (hYt hy').2),
      image_eq_zero_of_notMem_tsupport (show y ∉ tsupport u from fun hy' => h (ht hy')),
      zero_smul]

/-- Every C¹ ambient speed of compact relative support admits an
ambient extension of its normal multiple in the given open set. -/
theorem sv_surface_extend (ho : IsOpen W) (hm : M ⊆ W)
    (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport (M.domRestrict u)) :
    ∃ Y : E3 → E3, ContDiff ℝ 1 Y ∧ tsupport Y ⊆ W ∧ ∀ y ∈ M, Y y = u y • N y := by
  classical
  let k := Subtype.val '' tsupport (M.domRestrict u)
  have hc : IsCompact k := hk.isCompact.image continuous_subtype_val
  have hkm : k ⊆ M := Subtype.coe_image_subset M _
  let O := fun p : SVPatch M N => p.O
  obtain ⟨I, hI⟩ := hc.elim_finite_subcover O (fun p => p.ho)
    (fun y hy => mem_iUnion.mpr (hcov y (hkm hy)))
  have hsub : k ⊆ ⋃ j : I, O j.val := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp (hI hx)
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hjx⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E3)
    hc.isClosed (fun j : I => O j.val) (fun j => j.val.ho) hsub
  let w : I → E3 → ℝ := fun j y => ρ j y * u y
  have hw (j) : ContDiff ℝ 1 (w j) :=
    ((contMDiff_iff_contDiff.mp (ρ j).contMDiff).of_le (by simp)).mul hu
  choose Y hY using fun j : I => sv_extend_piece ho hm j.val (hw j)
    (tsupport_mul_subset_left.trans (hρ j))
  refine ⟨fun y => ∑ j, Y j y, ContDiff.sum (f := Y) fun j _ => (hY j).1, ?_, ?_⟩
  · refine Subset.trans (closure_minimal (s := Function.support (fun y => ∑ j, Y j y))
      ?_ (isClosed_iUnion_of_finite fun j => isClosed_tsupport (Y j)))
      (iUnion_subset fun j => (hY j).2.1)
    intro x hx
    by_contra hn
    exact hx (Finset.sum_eq_zero fun j _ =>
      image_eq_zero_of_notMem_tsupport (fun hj => hn (mem_iUnion.mpr ⟨j,hj⟩)))
  · intro y hy
    simp only [fun j => (hY j).2.2 y hy, w, ← Finset.sum_smul, ← Finset.sum_mul]
    by_cases h : u y = 0
    · rw [h, mul_zero]
    · have hmem : y ∈ k :=
        ⟨⟨y,hy⟩, subset_tsupport _ (show (⟨y,hy⟩ : M) ∈ Function.support
          (M.domRestrict u) from h), rfl⟩
      rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hmem, one_mul]

end RemovableSingularityLean.LocalGeometry
