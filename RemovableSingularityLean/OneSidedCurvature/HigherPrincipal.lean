/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherForm
public import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ellipticity and growth of the rotated angular flux

§4. In an orthonormal frame identify the planar quadratic
form and the inner product of the corresponding ambient vectors.
Control the normalized matrix by its two-dimensional trace identity.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open RemovalCriteria Matrix
open scoped RealInnerProductSpace

local notation "Vec" => Fin 2 → ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

variable {l L : ℝ} {e : Fin 2 → E3} {P : Mat}

@[expose] noncomputable def higherAmbient (e : Fin 2 → E3) (v : Vec) : E3 :=
  ∑ i, v i • e i

theorem higher_ambient_inner (he : Orthonormal ℝ e) (u v : Vec) :
    ⟪higherAmbient e u,higherAmbient e v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [higherAmbient, Fin.sum_univ_two, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp he, he.1, mul_comm]

theorem higher_ambient_sq (he : Orthonormal ℝ e) (v : Vec) :
    ‖higherAmbient e v‖ ^ 2 = higherSq v := by
  rw [← real_inner_self_eq_norm_sq, higher_ambient_inner he, higherSq, sq, sq]

theorem higher_ambient_sub (e : Fin 2 → E3) (u v : Vec) :
    higherAmbient e (u - v) = higherAmbient e u - higherAmbient e v := by
  simp only [higherAmbient, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private theorem higher_sq_matrix (hl : 0 < l) (hL : 0 < L)
    (hs : P.IsSymm) (he : frameElliptic l L P) (v : Vec) :
    higherSq (P *ᵥ v) ≤ 2 * L^2 * higherSq v := by
  have ht : P.trace ≤ 2 * L := by
    have h₀ : P 0 0 ≤ L := by simpa [frameQuadratic] using (he 1 0).2
    have h₁ : P 1 1 ≤ L := by simpa [frameQuadratic] using (he 0 1).2
    rw [Matrix.trace_fin_two]
    linarith only [h₀,h₁]
  obtain ⟨hd,_,htr⟩ := higher_det_bounds hl hs he
  have hv : 0 ≤ higherSq v := by unfold higherSq; positivity
  calc
    _ = P.trace * frameQuadratic P (v 0) (v 1) - P.det * higherSq v := by
      simp only [frameQuadratic, higherSq, mulVec, dotProduct, Matrix.det_fin_two,
        Matrix.trace_fin_two, Fin.sum_univ_two, hs.apply 0 1]
      ring
    _ ≤ P.trace * (L * higherSq v) := by
      exact (sub_le_self _ (mul_nonneg ((sq_nonneg _).trans hd) hv)).trans
        (mul_le_mul_of_nonneg_left (he _ _).2 htr.le)
    _ ≤ 2 * L * (L * higherSq v) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

/-- The ambient representative of the normalized principal part. -/
theorem higher_principal_bounds (hl : 0 < l) (hL : 0 < L)
    (hs : P.IsSymm) (hp : frameElliptic l L P) (he : Orthonormal ℝ e) (v : Vec) :
    let Z := higherAmbient e v
    let W := higherAmbient e ((Real.sqrt P.det)⁻¹ • (P *ᵥ v))
    l / L * ‖Z‖^2 ≤ ⟪W,Z⟫ ∧ ‖W‖ ≤ 2 * L / l * ‖Z‖ := by
  intro Z W
  let d := Real.sqrt P.det
  have hd : l ≤ d := (higher_root_det hl hs hp).2
  have hd' := hl.trans_le hd
  have hdL : d ≤ L := Real.sqrt_le_iff.mpr ⟨hL.le,(higher_det_bounds hl hs hp).2.1⟩
  have hZ : ‖Z‖^2 = higherSq v := higher_ambient_sq he v
  constructor
  · have hq : ⟪W,Z⟫ = frameQuadratic P (v 0) (v 1) / d := by
      unfold Z W
      rw [higher_ambient_inner he]
      simp only [d,frameQuadratic,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
        Fin.sum_univ_two, div_eq_mul_inv]
      ring
    rw [hZ,hq,div_mul_eq_mul_div]
    have hh := (hp (v 0) (v 1)).1
    exact div_le_div₀ (le_trans (by positivity) hh) hh hd' hdL
  have hW : ‖W‖^2 = higherSq (P *ᵥ v) / d^2 := by
    unfold W
    rw [higher_ambient_sq he]
    simp only [higherSq, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, d, div_eq_mul_inv]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [hW, mul_pow,hZ]
  have hv : 0 ≤ higherSq v := by unfold higherSq; positivity
  calc
    _ ≤ (2 * L^2 * higherSq v) / l^2 :=
      div_le_div₀ (by positivity) (higher_sq_matrix hl hL hs hp v)
        (by positivity) (by gcongr)
    _ ≤ _ := by
      rw [div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg L]) hv) (sq_nonneg _)

end RemovableSingularityLean.OneSidedCurvature
