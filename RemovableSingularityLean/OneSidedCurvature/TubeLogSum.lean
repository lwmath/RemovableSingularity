/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Tactic.Ring

/-!
# Summing the weak logarithmic tests

§4. Expand the numerator in the ambient orthonormal basis
to recover the vector in the energy and flux terms. Both identities
are algebraic and require no lower bound for the denominator.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem tube_log_sum {P : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hp : ∀ a b, P a b = P b a)
    (G A : E3 →L[ℝ] E3) (v T : E3) (s : ℝ) :
    let b := fun i => ⟪b₃ i,A v⟫
    let X := fun i => G (b₃ i)
    let Y := G (A v)
    let Z := ∑ i, P (G (A (b₃ i))) (X i)
    let U := fun i => s⁻¹ • G (A (b₃ i)) - (2 * b i / s ^ 2) • Y
    (∑ i, P (X i) (U i)) = Z / s - 2 * P Y Y / s ^ 2 ∧
      (∑ i, (b i / s) * P (X i) T) = P (s⁻¹ • Y) T := by
  intro b X Y Z U
  have he : ∑ i, b i • X i = Y := by
    simpa only [map_sum,map_smul] using congrArg G ((b₃).sum_repr' (A v))
  have h (w : E3) : (∑ i, b i * P (X i) w) = P Y w := by
    calc
      _ = ∑ i, P w (b i • X i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul,smul_eq_mul,hp w]
      _ = _ := by rw [← map_sum,he,hp]
  constructor
  · have hf (i) : P (X i) (U i) =
        s⁻¹ * P (G (A (b₃ i))) (X i) - (2 / s ^ 2) * (b i * P (X i) Y) := by
      unfold U
      rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hp (X i) (G (A (b₃ i)))]
      ring
    simp only [hf,Finset.sum_sub_distrib,← Finset.mul_sum,h]
    unfold Z
    ring
  have ht (i) : (b i / s) * P (X i) T = s⁻¹ * (b i * P (X i) T) := by ring
  simp only [ht,← Finset.mul_sum,h,map_smul,smul_apply,smul_eq_mul]

end RemovableSingularityLean.OneSidedCurvature
