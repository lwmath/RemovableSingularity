/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Anisotropic first variation tensor in an orthonormal frame

§2. Contract the matrix of the covariant derivative with
the anisotropic tensor. The trace and the adjoint expression show
that the result is independent of the frame.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped RealInnerProductSpace

/-- Contract the tensor with entries `g δᵢⱼ − nᵢ dⱼ` against the matrix
whose j-th column is the derivative in direction `b j`. -/
theorem av_tensor {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin 3) ℝ V)
    (n : V) (g : ℝ) (d : V →L[ℝ] ℝ) (A : V →L[ℝ] V) :
    ∑ i, ∑ j, (g * ⟪b i, b j⟫ - ⟪b i, n⟫ * d (b j)) * ⟪b i, A (b j)⟫ =
      LinearMap.trace ℝ V A.toLinearMap * g - d (A.adjoint n) := by
  rw [Finset.sum_comm, LinearMap.trace_eq_sum_inner _ b, Finset.sum_mul,
    ← b.sum_repr' (A.adjoint n), map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sub_mul, Finset.sum_sub_distrib, map_smul, smul_eq_mul, ContinuousLinearMap.coe_coe]
  congr 1
  · rw [mul_comm _ g, ← b.sum_inner_mul_inner (b j) (A (b j)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b j) (b i), mul_assoc]
  · rw [A.adjoint_inner_right, real_inner_comm n (A (b j)), ← b.sum_inner_mul_inner n (A (b j)),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm n (b i), mul_right_comm]

end RemovableSingularityLean.LocalGeometry
