/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherRoot
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two independent curvature entries

§4. The trace equation identifies the scalar term removed
by centering the weighted shape matrix. Its determinant recovers the
size of the two remaining components.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Center the weighted shape operator using the mixed trace. -/
@[expose] noncomputable def higherTensor (P A : Mat) (h : ℝ) : Mat :=
  higherRoot P * A * higherRoot P + (h / 2) • (1 : Mat)

/-- The regularized length of the two entries in the first row. -/
@[expose] noncomputable def higherV (T : Mat) : ℝ :=
  Real.sqrt (1 + T 0 0 ^ 2 + T 0 1 ^ 2)

theorem one_le_higherV (T : Mat) : 1 ≤ higherV T := by
  rw [higherV, Real.le_sqrt (by norm_num) (by positivity)]
  linarith only [sq_nonneg (T 0 0), sq_nonneg (T 0 1)]

private theorem higher_det_centered (T : Mat) (h : ℝ) (hs : T.IsSymm) (ht : T.trace = 0) :
    (T - (h / 2) • (1 : Mat)).det = h ^ 2 / 4 - (T 0 0 ^ 2 + T 0 1 ^ 2) := by
  rw [Matrix.trace_fin_two] at ht
  have he : T 1 1 = -T 0 0 := by linarith only [ht]
  simp [Matrix.det_fin_two, he, hs.apply 0 1]
  ring

/-- The trace equation and the positive root give the exact two-component
representation. The identity for its size uses only scalar invariants. -/
theorem higher_tensor_entries {P A : Mat} {h : ℝ}
    (hs : (higherRoot P).IsSymm) (hsq : higherRoot P * higherRoot P = P)
    (ha : A.IsSymm) (ht : (P * A).trace = -h) :
    let T := higherTensor P A h
    T.IsSymm ∧ T.trace = 0 ∧
    T = !![T 0 0, T 0 1; T 0 1, -T 0 0] ∧
    higherV T ^ 2 = 1 + h ^ 2 / 4 - P.det * A.det := by
  intro T
  have hB : (higherRoot P * A * higherRoot P).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hs.eq, ha.eq, mul_assoc]
  have hsym : T.IsSymm := hB.add (Matrix.isSymm_one.smul _)
  have htr : T.trace = 0 := by
    unfold T
    rw [higherTensor, Matrix.trace_add, Matrix.trace_mul_cycle,
      hsq, ht, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  refine ⟨hsym, htr, ?_, ?_⟩
  · have hh : T 1 1 = -T 0 0 := by
      rw [Matrix.trace_fin_two] at htr
      linarith only [htr]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hh, hsym.apply 0 1]
  · have he := higher_det_centered T h hsym htr
    have hu : T - (h / 2) • (1 : Mat) = higherRoot P * A * higherRoot P := add_sub_cancel_right _ _
    have hd : (higherRoot P).det * (higherRoot P).det = P.det := by
      rw [← Matrix.det_mul, hsq]
    rw [hu, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hd] at he
    rw [higherV, Real.sq_sqrt (by positivity)]
    linarith only [he]

/-- Quantitative comparison with constants chosen before the curvature.
Here D is the determinant of P and K is the Gauss curvature. -/
theorem higher_scale_constants {l M d H : ℝ} (hl : 0 < l) (hM : 0 < M) (hd : 0 < d)
    (hH : 0 ≤ H) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {V k D K h : ℝ}, 1 ≤ V → 0 ≤ k → l ^ 2 ≤ D → D ≤ M ^ 2 → |h| ≤ M →
      K ≤ H - d * k ^ 2 → |K| ≤ k ^ 2 / 2 → V ^ 2 = 1 + h ^ 2 / 4 - D * K →
      c * (1 + k) ≤ V ∧ V ≤ C * (1 + k) := by
  let t := l ^ 2 * d
  let L := 2 * (t + M ^ 2 * H + 1)
  have ht : 0 < t := mul_pos (sq_pos_of_pos hl) hd
  have hL : 0 < L := by
    unfold L
    positivity
  refine ⟨Real.sqrt (t / L), Real.sqrt (1 + M ^ 2), by positivity, by positivity, ?_⟩
  intro V k D K h hV hk hD hD' hh hK hK' he
  have hD₀ := (sq_pos_of_pos hl).trans_le hD
  have hV₂ : 1 ≤ V ^ 2 := one_le_pow₀ hV
  have hV₀ := zero_le_one.trans hV
  constructor
  · have hk' : t * k ^ 2 ≤ M ^ 2 * H + V ^ 2 := by
      unfold t
      linarith only [mul_le_mul_of_nonneg_right hD (mul_nonneg hd.le (sq_nonneg k)),
        mul_le_mul_of_nonneg_left hK hD₀.le, mul_le_mul_of_nonneg_right hD' hH, he, sq_nonneg h]
    apply (sq_le_sq₀ (by positivity) hV₀).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ hL]
    unfold L
    linarith only [hk', mul_nonneg ht.le (sq_nonneg (1 - k)),
      mul_le_mul_of_nonneg_left hV₂ (show 0 ≤ t + M ^ 2 * H by positivity)]
  · have hh' : h ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (hh.trans (le_abs_self M))
    have hb := mul_le_mul hD' hK' (abs_nonneg _) (sq_nonneg M)
    apply (sq_le_sq₀ hV₀ (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [he, hh', hb, mul_le_mul_of_nonneg_left (neg_le_abs K) hD₀.le,
      hk, sq_nonneg k, sq_nonneg M, sq_nonneg (M * k), mul_nonneg (sq_nonneg M) hk]

end RemovableSingularityLean.OneSidedCurvature
