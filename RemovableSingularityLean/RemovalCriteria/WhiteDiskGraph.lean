/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisksFill
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar coordinates on the filled comparison disk

§1 and §3. An orthonormal frame of the plane perpendicular to
the disk axis identifies the filled graph with a graph over the open
unit ball in two dimensions.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Metric Set Submodule
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Use the same linear isometry for the graph image and the regularity
of its height function, including at the filled point. -/
theorem white_disk_graph {n : E3} {v : E3 → ℝ} (hn : ‖n‖ = 1) (hv : v 0 = 0)
    (hc : ∀ y : E3, ⟪n, y⟫ = 0 → ‖y‖ < 1 → ContDiffAt ℝ 2 v y) :
    ∃ i : Plane →ₗᵢ[ℝ] E3, (∀ y, ⟪n, i y⟫ = 0) ∧
      (∀ y ∈ ball (0 : Plane) 1, ContDiffAt ℝ 2 (v ∘ i) y) ∧
      insert (0 : E3) (puncturedDisk n v) =
        (fun y : Plane => i y + v (i y) • n) '' ball (0 : Plane) 1 := by
  let K := (ℝ ∙ n)ᗮ
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hn' := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  let e : K ≃ₗᵢ[ℝ] Plane := (OrthonormalBasis.fromOrthogonalSpanSingleton 2 hn').repr
  let i := K.subtypeₗᵢ.comp e.symm.toLinearIsometry
  have hi (y : Plane) : ⟪n, i y⟫ = 0 :=
    mem_orthogonal_singleton_iff_inner_right.mp (e.symm y).property
  have hb (y : Plane) : ‖i y‖ < 1 ↔ y ∈ ball (0 : Plane) 1 := by
    rw [i.norm_map, mem_ball_zero_iff]
  refine ⟨i, hi, ?_, ?_⟩
  · intro y hy
    exact (hc _ (hi y) ((hb y).mpr hy)).comp y (f := i) i.toContinuousLinearMap.contDiff.contDiffAt
  ext x
  constructor
  · rintro (rfl | ⟨hx, hx', _⟩)
    · exact ⟨0, mem_ball_self zero_lt_one, by simp only [map_zero, hv, zero_smul, add_zero]⟩
    let a : K := ⟨diskBase n x, mem_orthogonal_singleton_iff_inner_right.mpr
      (diskBase_orthogonal hn x)⟩
    have he : i (e a) = diskBase n x := congrArg Subtype.val (e.symm_apply_apply a)
    refine ⟨e a, (hb _).mp (by rwa [he]), ?_⟩
    change i (e a) + v (i (e a)) • n = x
    rw [he, ← leafPoint_graphHeight, leafPoint, hx, neg_zero, zero_smul, add_zero]
  · rintro ⟨y, hy, rfl⟩
    rcases eq_or_ne (i y + v (i y) • n) 0 with hz | hz
    · exact Or.inl hz
    have hp := diskBase_graph hn (hi y) (v (i y))
    refine Or.inr ⟨?_, by rw [hp]; exact (hb y).mpr hy, hz⟩
    change ⟪n, i y + v (i y) • n⟫ - v (diskBase n (i y + v (i y) • n)) = 0
    rw [hp, inner_add_right, hi, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one, zero_add, sub_self]

end RemovableSingularityLean.RemovalCriteria
