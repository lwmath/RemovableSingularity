/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-!
# Projection onto the central tangent plane

§2. Encode the tangent plane by an isometric frame and project
using its adjoint. A quantitative inclination bound controls the
inverse on all nearby tangent planes.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature Metric
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S K : Set Space} {x y n : Space} {f : Space → ℝ} {C R L : ℝ}

variable {i : Plane →ₗᵢ[ℝ] Space} {P : Space →L[ℝ] Plane} {m : Space}

open scoped InnerProductSpace

theorem exists_tangent_frame (hn : ‖n‖ = 1) :
    ∃ (i : Plane →ₗᵢ[ℝ] Space) (P : Space →L[ℝ] Plane),
      (∀ a, ⟪n, i a⟫ = 0) ∧ ‖P‖ ≤ 1 ∧ ∀ v, i (P v) + ⟪n, v⟫ • n = v := by
  let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let E := (ℝ ∙ n)ᗮ
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  let I : Plane →ₗᵢ[ℝ] Space := E.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hi (a : Plane) : ⟪n, I a⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b.repr.symm a).property
  refine ⟨I, I.toContinuousLinearMap.adjoint, hi, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact I.norm_toContinuousLinearMap_le
  intro v
  have ht : v - ⟪n, v⟫ • n ∈ I.toContinuousLinearMap.range := by
    rw [gap_frame_range hn hi, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]
  obtain ⟨w, hw⟩ := ht
  change I w = _ at hw
  rw [← eq_sub_iff_add_eq, ← hw]
  apply congrArg I
  apply ext_inner_right ℝ
  intro a
  rw [ContinuousLinearMap.adjoint_inner_left, ← I.inner_map_map w a, hw,
    inner_sub_left, real_inner_smul_left, hi a, mul_zero, sub_zero]
  rfl

private theorem abs_inner_le_of_aligned (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (ht : 31 / 32 ≤ ⟪m, n⟫) {v : Space} (hv : ⟪m, v⟫ = 0) :
    |⟪n, v⟫| ≤ 1 / 4 * ‖v‖ := by
  have he : ‖n - m‖ ≤ 1 / 4 := by
    have hh := norm_sub_sq_real n m
    rw [real_inner_comm m n, hm, hn] at hh
    nlinarith
  have h := abs_real_inner_le_norm (n - m) v
  rw [inner_sub_left, hv, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem tangent_projection_bound (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hp : ∀ v, i (P v) + ⟪n, v⟫ • n = v)
    (ht : 31 / 32 ≤ |⟪m, n⟫|) {v : Space} (hv : ⟪m, v⟫ = 0) :
    ‖v‖ ≤ 4 / 3 * ‖P v‖ := by
  have he : |⟪n, v⟫| ≤ 1 / 4 * ‖v‖ := by
    rcases le_abs.mp ht with h | h
    · exact abs_inner_le_of_aligned hn hm h hv
    · exact abs_inner_le_of_aligned hn ((norm_neg m).trans hm)
        (by rwa [inner_neg_left]) (by rw [inner_neg_left, hv, neg_zero])
  have hb := norm_add_le (i (P v)) (⟪n, v⟫ • n)
  rw [hp, i.norm_map, norm_smul, Real.norm_eq_abs, hn, mul_one] at hb
  linarith

end RemovableSingularityLean.LocalGeometry
