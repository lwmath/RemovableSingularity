/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.RadialBarrier
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The positive square root in a tangent frame

§4. The explicit two-dimensional formula remains regular
at a repeated eigenvalue. No principal directions need to be chosen.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open RemovalCriteria

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

variable {P : Mat} {l L : ℝ}

/-- The two-dimensional square root expressed using trace and determinant. -/
@[expose] noncomputable def higherRoot (P : Mat) : Mat :=
  (Real.sqrt (P.trace + 2 * Real.sqrt P.det))⁻¹ • (P + Real.sqrt P.det • (1 : Mat))

/-- Lower ellipticity controls the determinant even at a repeated eigenvalue. -/
theorem higher_det_bounds (hl : 0 < l) (hs : P.IsSymm) (he : frameElliptic l L P) :
    l ^ 2 ≤ P.det ∧ P.det ≤ L ^ 2 ∧ 0 < P.trace := by
  have ha : l ≤ P 0 0 ∧ P 0 0 ≤ L := by simpa [frameQuadratic] using he 1 0
  have hd : l ≤ P 1 1 ∧ P 1 1 ≤ L := by simpa [frameQuadratic] using he 0 1
  have ha' := hl.trans_le ha.1
  have hd' := hl.trans_le hd.1
  have hL := ha'.trans_le ha.2
  rw [Matrix.det_fin_two, hs.apply 0 1, Matrix.trace_fin_two]
  refine ⟨?_, ?_, add_pos ha' hd'⟩
  · have hh := (he (P 0 1) (-(P 0 0))).1
    rw [frameQuadratic, hs.apply 0 1] at hh
    refine le_trans (show l ^ 2 ≤ l * P 0 0 by
      rw [sq]
      exact mul_le_mul_of_nonneg_left ha.1 hl.le) ?_
    apply le_of_mul_le_mul_left _ ha'
    linarith only [hh, mul_nonneg hl.le (sq_nonneg (P 0 1))]
  · rw [sq]
    exact (sub_le_self _ (mul_self_nonneg _)).trans (mul_le_mul ha.2 hd.2 hd'.le hL.le)

private theorem higher_positive (hl : 0 < l) (hs : P.IsSymm) (he : frameElliptic l L P) :
    P.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hs, ?_⟩
  intro v hv
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    rcases eq_or_ne (v 0) 0 with h | h
    · have h' : v 1 ≠ 0 := by
        intro hz
        apply hv
        funext i
        fin_cases i
        · exact h
        · exact hz
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have hq : 0 < frameQuadratic P (v 0) (v 1) := (mul_pos hl hpos).trans_le (he _ _).1
  convert hq using 1
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, frameQuadratic]
  ring

private theorem higher_numerator_sq (P : Mat) (d : ℝ) (hd : d ^ 2 = P.det) :
    (P + d • (1 : Mat)) * (P + d • (1 : Mat)) = (P.trace + 2 * d) • P := by
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith only [hd]

/-- The positive root, with the positive branch fixed also for scalar matrices. -/
theorem higherRoot_spec (hl : 0 < l) (hs : P.IsSymm) (he : frameElliptic l L P) :
    (higherRoot P).IsSymm ∧ (higherRoot P).PosDef ∧ higherRoot P * higherRoot P = P := by
  obtain ⟨hdet,_,htr⟩ := higher_det_bounds hl hs he
  have hd := (sq_pos_of_pos hl).trans_le hdet
  have hp := Real.sqrt_pos.mpr hd
  have ht := add_pos htr (mul_pos (by norm_num : (0 : ℝ) < 2) hp)
  refine ⟨(hs.add (Matrix.isSymm_one.smul _)).smul _,
    ((higher_positive hl hs he).add (Matrix.PosDef.one.smul hp)).smul
      (inv_pos.mpr (Real.sqrt_pos.mpr ht)), ?_⟩
  rw [higherRoot, smul_mul_assoc, mul_smul_comm,
    higher_numerator_sq P _ (Real.sq_sqrt hd.le), smul_smul, smul_smul,
    ← sq, inv_pow, Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne', one_smul]

/-- Identity for the positive quarter turn in the first-order system. -/
theorem higherRoot_rotation (hs : P.IsSymm) :
    let J : Mat := !![0, -1; 1, 0]
    higherRoot P * J * higherRoot P = (higherRoot P).det • J := by
  have hB : (higherRoot P).IsSymm := (hs.add (Matrix.isSymm_one.smul _)).smul _
  intro J
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hB.apply 0 1] <;> ring

end RemovableSingularityLean.OneSidedCurvature
