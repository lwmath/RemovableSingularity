/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherCovariant
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NoncommRing

/-!
# The moving connection on a chart overlap

§4. Differentiate the inner products defining the
transition matrix in a common direction. In the covariant tensor
derivative the derivatives of the transition cancel on both slots.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

variable {E₁ E₂ : Fin 2 → Plane → E3} {y z : Plane}

private theorem overlap_reverse {P : Mat} {u w : Fin 2 → E3}
    (hP : P.transpose * P = 1) (hw : ∀ i, w i = ∑ j, P i j • u j) (j : Fin 2) :
    ∑ i, P i j • w i = u j := by
  have he (k) : ∑ i, P i j * P i k = if j = k then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun A : Mat => A j k) hP
  simp_rw [hw, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, he]
  simp

/-- Differentiate the cross-frame matrix using the direction in each
chart. Orthonormality in the first chart accounts for the minus sign. -/
theorem higher_connection_overlap {Φ : Plane → Plane}
    (hΦ : ContDiffAt ℝ 1 Φ y) (hd₁ : ∀ i, ContDiffAt ℝ 1 (E₁ i) y)
    (hd₂ : ∀ i, ContDiffAt ℝ 1 (E₂ i) (Φ y))
    (he₁ : ∀ᶠ z in 𝓝 y, Orthonormal ℝ (fun i => E₁ i z)) (v : Plane) :
    let P := fun z => Matrix.of fun i j => ⟪E₂ i (Φ z),E₁ j z⟫
    let dP := Matrix.of fun i j => D (fun z => P z i j) y v
    (P y).transpose * P y = 1 → (∀ i, E₂ i (Φ y) = ∑ j, P y i j • E₁ j y) →
    dP = higherConnection E₂ (Φ y) (D Φ y v) * P y - P y * higherConnection E₁ y v := by
  intro P dP hP he
  have he' := overlap_reverse (u := fun i => E₁ i y) (w := fun i => E₂ i (Φ y)) hP he
  have h₁ (i) := (hd₁ i).differentiableAt one_ne_zero
  have h₂ (i) := (hd₂ i).differentiableAt one_ne_zero
  have hs := higher_connection_skew h₁ he₁ v
  ext i j
  have h := ((h₂ i).hasFDerivAt.comp y
    (hΦ.differentiableAt one_ne_zero).hasFDerivAt).inner ℝ (h₁ j).hasFDerivAt
  have hd : dP i j =
      ⟪E₂ i (Φ y),D (E₁ j) y v⟫ + ⟪D (E₂ i) (Φ y) (D Φ y v),E₁ j y⟫ :=
    DFunLike.congr_fun h.fderiv v
  rw [hd, he i, ← he' j, sum_inner, inner_sum, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.mul_apply, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by
      rw [real_inner_smul_right, mul_comm]
      rfl
  · exact Finset.sum_congr rfl fun k _ => by
      rw [real_inner_smul_left, real_inner_comm]
      change P y i k * higherConnection E₁ y v j k = _
      rw [hs j k, mul_neg]

/-- Covariant derivatives transform by conjugation and the normal
sign. The transposes agree with both slots in higherCovariant. -/
theorem higher_covariant_overlap {P dP T₁ T₂ : Mat} {dt₁ dt₂ : Fin 2 → Mat}
    {v w : Plane} {ε : ℝ}
    (hP : dP = higherConnection E₂ z w * P - P * higherConnection E₁ y v)
    (ht : T₂ = ε • (P * T₁ * P.transpose))
    (hdt : (∑ k, (e).repr w k • dt₂ k) = ε •
      (dP * T₁ * P.transpose + P * (∑ k, (e).repr v k • dt₁ k) * P.transpose +
        P * T₁ * dP.transpose)) :
    higherCovariant T₂ dt₂ E₂ z w =
      ε • (P * higherCovariant T₁ dt₁ E₁ y v * P.transpose) := by
  simp only [higherCovariant, hdt, ht, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    hP, Matrix.transpose_sub, Matrix.transpose_mul]
  congr 1
  noncomm_ring

end RemovableSingularityLean.OneSidedCurvature
