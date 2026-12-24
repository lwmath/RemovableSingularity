/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherTensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The angular form and its first-order error

§4. Use the same positive root in the differentiated
trace-free equation and the flux identity. Square the error estimate
to avoid dividing by the size of the trace-free part.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open RemovalCriteria Matrix

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ
local notation "J" => (!![0, -1; 1, 0] : Mat)

@[expose] noncomputable def higherSq (v : Vec) : ℝ := v 0 ^ 2 + v 1 ^ 2

@[expose] noncomputable def higherDefect (P : Mat) (X Y : Vec) : Vec :=
  higherRoot P *ᵥ X - J *ᵥ (higherRoot P *ᵥ Y)

variable {P : Mat} {l L : ℝ}

theorem higher_root_det (hl : 0 < l) (hs : P.IsSymm) (he : frameElliptic l L P) :
    (higherRoot P).det = Real.sqrt P.det ∧ l ≤ Real.sqrt P.det := by
  obtain ⟨_,hp,hq⟩ := higherRoot_spec hl hs he
  have hd : (higherRoot P).det ^ 2 = P.det := by rw [sq, ← det_mul, hq]
  exact ⟨(Real.sqrt_eq_iff_mul_self_eq_of_pos hp.det_pos).mpr (by rw [← sq, hd]) |>.symm,
    Real.le_sqrt_of_sq_le (higher_det_bounds hl hs he).1⟩

private theorem turn_sq (v : Vec) : J *ᵥ (J *ᵥ v) = -v := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

private theorem root_sq (hl : 0 < l) (hs : P.IsSymm) (he : frameElliptic l L P) (v : Vec) :
    higherSq (higherRoot P *ᵥ v) ≤ L * higherSq v := by
  obtain ⟨hs',_,h⟩ := higherRoot_spec hl hs he
  refine le_trans (le_of_eq ?_) (he (v 0) (v 1)).2
  calc
    _ = frameQuadratic (higherRoot P * higherRoot P) (v 0) (v 1) := by
      simp only [frameQuadratic, higherSq, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        hs'.apply 0 1]
      ring
    _ = _ := by rw [h]

private theorem combination_sq (v : Vec) (a b : ℝ) :
    higherSq (a • v + b • (J *ᵥ v)) = (a ^ 2 + b ^ 2) * higherSq v := by
  simp [higherSq, dotProduct, Fin.sum_univ_two]
  ring

theorem higher_log_identity (hl : 0 < l) (hs : P.IsSymm) (he : frameElliptic l L P)
    (X Y : Vec) (a b : ℝ) :
    let R := higherDefect P X Y
    P *ᵥ (a • X + b • Y) - Real.sqrt P.det • (J *ᵥ (a • Y - b • X)) =
      higherRoot P *ᵥ (a • R + b • (J *ᵥ R)) := by
  intro R
  let B := higherRoot P
  have hB := (higherRoot_spec hl hs he).2.2
  have hJ (v : Vec) : B *ᵥ (J *ᵥ (B *ᵥ v)) = Real.sqrt P.det • (J *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec,
      show B * J * B = B.det • J from higherRoot_rotation hs,
      smul_mulVec, show B.det = _ from (higher_root_det hl hs he).1]
  have h₁ : B *ᵥ R = P *ᵥ X - Real.sqrt P.det • (J *ᵥ Y) := by
    change B *ᵥ (B *ᵥ X - J *ᵥ (B *ᵥ Y)) = _
    rw [mulVec_sub, hJ, mulVec_mulVec, hB]
  have h₂ : B *ᵥ (J *ᵥ R) = Real.sqrt P.det • (J *ᵥ X) + P *ᵥ Y := by
    change B *ᵥ (J *ᵥ (B *ᵥ X - J *ᵥ (B *ᵥ Y))) = _
    rw [mulVec_sub, turn_sq, sub_neg_eq_add, mulVec_add, hJ, mulVec_mulVec, hB]
  rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_smul,
    mulVec_add, mulVec_smul, mulVec_smul, h₁, h₂]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Squared size of the numerator in the error term, before dividing
by the determinant and V². -/
theorem higher_log_error (hl : 0 < l) (hL : 0 ≤ L) (hs : P.IsSymm)
    (he : frameElliptic l L P) (X Y : Vec) {a b V C : ℝ}
    (hv : a ^ 2 + b ^ 2 ≤ V ^ 2)
    (hr : higherSq (higherDefect P X Y) ≤ C * V ^ 4) :
    higherSq (P *ᵥ (a • X + b • Y) - Real.sqrt P.det • (J *ᵥ (a • Y - b • X))) ≤
      L * C * V ^ 6 := by
  rw [higher_log_identity hl hs he X Y a b]
  refine (root_sq hl hs he _).trans ?_
  rw [combination_sq]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul hv hr
    (by unfold higherSq; positivity) (sq_nonneg _)) hL
  exact h.trans_eq (by ring)

/-- The signed Jacobian has a one-sided upper bound even at a zero
of the trace-free entries. -/
theorem higher_det_error (hl : 0 < l) (hs : P.IsSymm) (he : frameElliptic l L P)
    (X Y : Vec) {C V : ℝ} (hC : 0 ≤ C)
    (hr : higherSq (higherDefect P X Y) ≤ C * V ^ 4) :
    X 0 * Y 1 - X 1 * Y 0 ≤ C / (4 * l) * V ^ 4 := by
  let B := higherRoot P
  let x := B *ᵥ X
  let y := B *ᵥ Y
  have heq : B.det * (X 0 * Y 1 - X 1 * Y 0) = x 0 * y 1 - x 1 * y 0 := by
    simp only [x,y,Matrix.det_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hd : l ≤ B.det := by
    obtain ⟨h,h'⟩ := higher_root_det hl hs he
    exact h'.trans_eq h.symm
  have hb : (x 0 + y 1) ^ 2 + (x 1 - y 0) ^ 2 ≤ C * V ^ 4 := by
    change higherSq (x - J *ᵥ y) ≤ _ at hr
    simpa [higherSq, dotProduct, Fin.sum_univ_two] using hr
  apply le_of_mul_le_mul_left _ (hl.trans_le hd)
  rw [heq]
  calc
    _ ≤ C * V ^ 4 / 4 := by
      linarith only [hb,sq_nonneg (x 0 - y 1),sq_nonneg (x 1 + y 0)]
    _ = l * (C / (4 * l) * V ^ 4) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)

end RemovableSingularityLean.OneSidedCurvature
