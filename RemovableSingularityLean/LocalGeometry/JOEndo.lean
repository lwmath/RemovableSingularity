/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOTangent
import RemovableSingularityLean.LocalGeometry.JOShape
import Mathlib.Tactic.Ring

/-!
# Shape endomorphism extended by zero

§2. Recover the ambient endomorphism from a regular
immersion. Extension in the normal direction is by zero.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {X N : Plane → E3} {p : Plane} {n : E3}

theorem jo_shape_extension
    (hc : ContDiffAt ℝ 2 X p) (hi : Function.Injective (D X p))
    (hN : DifferentiableAt ℝ N p) (hn : ∀ᶠ y in 𝓝 p, ‖N y‖ = 1)
    (ht : ∀ᶠ y in 𝓝 p, ∀ v, ⟪N y, D X y v⟫ = 0) :
    ∃ A : E3 →L[ℝ] E3, (∀ v, A (D X p v) = D N p v) ∧
      (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) ∧ A (N p) = 0 := by
  obtain ⟨f, he, hf⟩ := jo_patch_frame hn.self_of_nhds
  choose v hv using fun i =>
    (jo_patch_range hn.self_of_nhds hi ht.self_of_nhds _).mp (hf i)
  let A := joColumn f (fun i => D N p (v i))
  have hs (i j) : ⟪D N p (v i), f j⟫ = ⟪D N p (v j), f i⟫ := by
    simpa only [hv] using jo_patch_symm hc hN ht (v i) (v j)
  have heq (w : Plane) : A (D X p w) = D N p w := by
    have hu : (∑ i, ⟪D X p w, f i⟫ • v i) = w := by
      apply hi
      simp only [map_sum, map_smul, hv]
      exact jo_tangent_expansion hn.self_of_nhds he hf (ht.self_of_nhds w)
    have h := congrArg (D N p) hu
    simpa only [map_sum, map_smul, A, jo_column_apply] using h
  have expand (w z : E3) : ⟪A w, z⟫ =
      ∑ i, ∑ j, ⟪w, f i⟫ * (⟪D N p (v i), f j⟫ * ⟪f j, z⟫) := by
    simp only [A, jo_column_apply, sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (fun u => ⟪u, z⟫)
      (jo_tangent_expansion hn.self_of_nhds he hf (jo_normal_tangent hN hn (v i)))
    simp only [sum_inner, real_inner_smul_left] at h
    rw [← h, Finset.mul_sum]
  refine ⟨A, heq, fun w z => ?_, ?_⟩
  · rw [real_inner_comm (A z) w, expand, expand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hs i j, real_inner_comm (f i) w, real_inner_comm z (f j)]
    ring
  · simp [A, jo_column_apply, hf]

end RemovableSingularityLean.LocalGeometry
