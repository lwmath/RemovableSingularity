/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherCovariant
public import RemovableSingularityLean.OneSidedCurvature.HigherWeakTensor
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Covariant differentiation of the centered tensor

§4. Change coordinate weak partials to directional
derivatives and subtract the two frame terms. Skew symmetry of the
connection cancels the corrections at the inner contraction indices.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology Matrix
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {E : Fin 2 → Plane → E3} {p : Plane}

private theorem higher_tensor_correction (A B dA dB Γ : Mat) (h dh : ℝ)
    (hs : Γ.transpose = -Γ) :
    let T := B * A * B + (h / 2) • (1 : Mat)
    higherTensorDeriv B A dB dA dh - Γ * T - T * Γ.transpose =
      higherTensorDeriv B A (dB - Γ * B - B * Γ.transpose)
        (dA - Γ * A - A * Γ.transpose) dh := by
  intro T
  simp only [higherTensorDeriv, T, hs, mul_neg, sub_neg_eq_add, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  noncomm_ring

private theorem higher_tensor_direction (A B : Mat) (dA dB : Fin 2 → Mat)
    (dh : Plane →L[ℝ] ℝ) (v : Plane) :
    (∑ k, ((e).repr v k) • higherTensorDeriv B A (dB k) (dA k) (dh (e k))) =
      higherTensorDeriv B A (∑ k, ((e).repr v k) • dB k)
        (∑ k, ((e).repr v k) • dA k) (dh v) := by
  have he : ∑ k, (e).repr v k * dh (e k) = dh v := by
    simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, (e).sum_repr]
  rw [← he]
  simp only [higherTensorDeriv, Fin.sum_univ_two, smul_add, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, add_div, add_smul, smul_smul, mul_div_assoc]
  abel

theorem higher_covariant_product (hd : ∀ i, DifferentiableAt ℝ (E i) p)
    (he : ∀ᶠ y in 𝓝 p, Orthonormal ℝ (fun i => E i y))
    (A B : Mat) (dA dB : Fin 2 → Mat) (h : ℝ) (dh : Plane →L[ℝ] ℝ) (v : Plane) :
    let T := B * A * B + (h / 2) • (1 : Mat)
    let dT := fun k => higherTensorDeriv B A (dB k) (dA k) (dh (e k))
    higherCovariant T dT E p v =
      higherTensorDeriv B A (higherCovariant B dB E p v)
        (higherCovariant A dA E p v) (dh v) := by
  intro T dT
  have hs : (higherConnection E p v).transpose = -higherConnection E p v :=
    Matrix.ext fun i j => higher_connection_skew hd he v j i
  simp only [higherCovariant, dT, higher_tensor_direction]
  exact higher_tensor_correction _ _ _ _ _ _ _ hs

/-- The angular term in Da,Db comes from both tensor slots. -/
theorem higher_covariant_entries (hd : ∀ i, DifferentiableAt ℝ (E i) p)
    (he : ∀ᶠ y in 𝓝 p, Orthonormal ℝ (fun i => E i y))
    (a b : ℝ) (da db : Fin 2 → ℝ) (v : Plane) :
    let ω := higherConnection E p v 0 1
    let X := (∑ k, (e).repr v k * da k) - 2 * b * ω
    let Y := (∑ k, (e).repr v k * db k) + 2 * a * ω
    higherCovariant !![a,b;b,-a] (fun k => !![da k, db k; db k, -da k]) E p v =
      !![X,Y;Y,-X] := by
  intro ω X Y
  have hz (i) : higherConnection E p v i i = 0 := by
    linarith only [higher_connection_skew hd he v i i]
  have h₁ : higherConnection E p v 1 0 = -ω := higher_connection_skew hd he v 1 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [higherCovariant, Fin.sum_univ_two, Matrix.mul_apply, vecMul, dotProduct,
      X, Y, hz, h₁, ω] <;> ring

end RemovableSingularityLean.OneSidedCurvature
