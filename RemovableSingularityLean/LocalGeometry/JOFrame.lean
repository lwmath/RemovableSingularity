/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Tangent contractions with the shape operator

§2. The shape columns are expressed in the ambient space.
The Frobenius contraction with the square of the shape endomorphism
can be computed as the sum of its column energies.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

variable {n : E3} {e A : Fin 2 → E3}

theorem jo_tangent_expansion (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    {v : E3} (hv : ⟪n, v⟫ = 0) : (∑ i, ⟪v, e i⟫ • e i) = v := by
  let a : Fin 3 → E3 := ![e 0, e 1, n]
  have hen (i) : ⟪e i, n⟫ = 0 := (real_inner_comm n _).trans (ht i)
  have hor : Orthonormal ℝ a := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [a, orthonormal_iff_ite.mp he, ht, hen, hn, he.1]
  let b := OrthonormalBasis.mk hor
    (hor.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have h := b.sum_repr v
  simp only [OrthonormalBasis.repr_apply_apply, Fin.sum_univ_three, b, OrthonormalBasis.coe_mk] at h
  change ⟪e 0, v⟫ • e 0 + ⟪e 1, v⟫ • e 1 + ⟪n, v⟫ • n = v at h
  rw [hv, zero_smul, add_zero] at h
  rw [Fin.sum_univ_two, real_inner_comm _ v, real_inner_comm (e 1) v]
  exact h

theorem jo_trace_square (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (ha : ∀ i, ⟪n, A i⟫ = 0)
    (hs : ∀ i j, ⟪A i, e j⟫ = ⟪A j, e i⟫)
    (P : E3 →L[ℝ] E3 →L[ℝ] ℝ) :
    (∑ i, P (e i) (∑ j, ⟪A i, e j⟫ • A j)) = ∑ i, P (A i) (A i) := by
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (fun v => P v (A j)) (jo_tangent_expansion hn he ht (ha j))
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by rw [hs i j]

end RemovableSingularityLean.LocalGeometry
