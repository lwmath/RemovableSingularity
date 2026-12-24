/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOFrame
public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases

/-!
# The cofactor normal in an adapted frame

§2. In the orthonormal basis ending in the given unit normal,
the last row of the adjugate uses only tangential derivatives.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "End₃" => E3 →L[ℝ] E3

private theorem sv_det (A : End₃) (b : OrthonormalBasis (Fin 3) ℝ E3) :
    (Matrix.of fun i j => ⟪b i, A (b j)⟫).det = A.toLinearMap.det := by
  rw [← LinearMap.det_toMatrix b.toBasis]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

private theorem sv_cofactor_row (A : End₃) (ha : (spatialMatrix A).det ≠ 0)
    (b : OrthonormalBasis (Fin 3) ℝ E3) :
    cofactorNormal A (b 2) =
      ∑ i, (Matrix.of fun k j => ⟪b k, A (b j)⟫).adjugate 2 i • b i := by
  let M := Matrix.of fun k j => ⟪b k, A (b j)⟫
  have hd : M.det = (spatialMatrix A).det := (sv_det A b).trans (sv_det A b₃).symm
  have hsur : Function.Surjective A := by
    apply (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp
    intro v w h
    change A v = A w at h
    have hu := cofactorNormal_pair A (v - w) (v - w)
    rw [map_sub, h, sub_self, inner_zero_right, real_inner_self_eq_norm_sq] at hu
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hu.symm).resolve_left ha)))
  have hcol (j) : ⟪∑ i, M.adjugate 2 i • b i, A (b j)⟫ =
      ⟪cofactorNormal A (b 2), A (b j)⟫ := by
    rw [cofactorNormal_pair, sum_inner]
    simp only [real_inner_smul_left]
    change (∑ i, M.adjugate 2 i * M i j) = _
    rw [← Matrix.mul_apply, Matrix.adjugate_mul, hd, orthonormal_iff_ite.mp b.orthonormal]
    simp [Matrix.one_apply]
  symm
  apply ext_inner_right ℝ
  intro v
  obtain ⟨w, rfl⟩ := hsur v
  rw [← b.sum_repr' w, map_sum, inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, real_inner_smul_right, real_inner_smul_right, hcol]

theorem sv_cofactor_frame {n : E3} {e : Fin 2 → E3}
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    {A : End₃} (ha : (spatialMatrix A).det ≠ 0) :
    cofactorNormal A n =
      (⟪e 1, A (e 0)⟫ * ⟪n, A (e 1)⟫ - ⟪e 1, A (e 1)⟫ * ⟪n, A (e 0)⟫) • e 0 +
      (-(⟪e 0, A (e 0)⟫ * ⟪n, A (e 1)⟫) + ⟪e 0, A (e 1)⟫ * ⟪n, A (e 0)⟫) • e 1 +
      (⟪e 0, A (e 0)⟫ * ⟪e 1, A (e 1)⟫ - ⟪e 0, A (e 1)⟫ * ⟪e 1, A (e 0)⟫) • n := by
  let a : Fin 3 → E3 := ![e 0, e 1, n]
  have hen (i) : ⟪e i, n⟫ = 0 := (real_inner_comm n _).trans (ht i)
  have hor : Orthonormal ℝ a := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [a, orthonormal_iff_ite.mp he, ht, hen, hn, he.1]
  let b := OrthonormalBasis.mk hor
    (hor.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have h := sv_cofactor_row A ha b
  rw [Fin.sum_univ_three, Matrix.adjugate_fin_three] at h
  simpa [b, a] using h

end RemovableSingularityLean.LocalGeometry
