/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic.Ring

/-!
# Planar differentials at the zeros of the extended field

§3. For the winding computation at a simple zero, the sign
of the determinant determines which of the complex-linear and
conjugate-linear parts dominates on the unit circle.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Complex Module

/-- Split a real-linear map of the complex plane into its linear and
antilinear parts and compute its real determinant. -/
theorem index_linear (L : ℂ →L[ℝ] ℂ) :
    ∃ A B : ℂ, (∀ z : ℂ, L z = A * z + B * star z) ∧ L.det = ‖A‖ ^ 2 - ‖B‖ ^ 2 := by
  refine ⟨(L 1 - I * L I) / 2, (L 1 + I * L I) / 2, ?_, ?_⟩
  · intro z
    have hz : z.re • (1 : ℂ) + z.im • I = z := by
      rw [real_smul, real_smul, mul_one, re_add_im]
    conv_lhs => rw [← hz, map_add, map_smul, map_smul]
    rw [Complex.ext_iff]
    simp only [add_re, add_im, sub_re, sub_im, smul_re, smul_im, smul_eq_mul,
      mul_re, mul_im, div_ofNat_re, div_ofNat_im, I_re, I_im, star_def, conj_re, conj_im]
    constructor <;> ring
  · rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr,
      Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe,
      Complex.sq_norm, normSq_apply, div_ofNat_re, div_ofNat_im, sub_re, sub_im,
      add_re, add_im, I_mul_re, I_mul_im]
    ring

/-- In collar coordinates the columns of the differential are the
images of the tangential and outward coordinate vectors, in that order. -/
theorem index_det_pair (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (!![(L (1, 0)).1, (L (0, 1)).1; (L (1, 0)).2, (L (0, 1)).2] :
      Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ),
    Matrix.det_fin_two, Matrix.det_fin_two_of]
  simp only [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr, Basis.finTwoProd_zero,
    Basis.finTwoProd_one, Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe]

end RemovableSingularityLean.FiniteGenus
