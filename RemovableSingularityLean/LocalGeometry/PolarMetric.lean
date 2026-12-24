/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphBasis
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The polar differential and its Gram determinant

§2. Work in the coordinates (arclength, angle). Use the graph metric
on the range and the coordinate basis on the parameter plane.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


/-- Recover both columns of the total differential from ordinary derivatives. -/
theorem polar_columns {F : ℝ × ℝ → E} {t θ : ℝ} {v w : E}
    (hf : DifferentiableAt ℝ F (t, θ))
    (ht : HasDerivAt (fun r => F (r, θ)) v t)
    (hθ : HasDerivAt (fun φ => F (t, φ)) w θ) :
    fderiv ℝ F (t, θ) (1, 0) = v ∧ fderiv ℝ F (t, θ) (0, 1) = w :=
  ⟨(hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ))).unique ht,
   (hf.hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ))).unique hθ⟩

variable {p : E →L[ℝ] ℝ} {L : (ℝ × ℝ) →L[ℝ] E} {j : ℝ}

theorem graphMetric_polar {v w : E}
    (hv : graphMetric p v v = 1) (hw : graphMetric p w w = 1)
    (ho : graphMetric p v w = 0) (ht : L (1, 0) = v) (hθ : L (0, 1) = j • w)
    (x y : ℝ × ℝ) :
    graphMetric p (L x) (L y) = x.1 * y.1 + j ^ 2 * x.2 * y.2 := by
  have he (z : ℝ × ℝ) : L z = z.1 • v + z.2 • j • w := by
    conv => lhs; arg 2; rw [show z = z.1 • (1, (0 : ℝ)) + z.2 • ((0 : ℝ), 1) by
      ext <;> simp]
    rw [map_add, map_smul, map_smul, ht, hθ]
  have ho' : graphMetric p w v = 0 := by
    rw [graphMetric, real_inner_comm, mul_comm]
    exact ho
  simp only [he, ← graphMetricForm_apply, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  simp only [graphMetricForm_apply, hv, hw, ho, ho']
  ring

/-- Riemannian area density with respect to the coordinate measure. -/
@[expose] noncomputable def polarDensity (p : E →L[ℝ] ℝ) (L : (ℝ × ℝ) →L[ℝ] E) : ℝ :=
  let e : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
  Real.sqrt (Matrix.det (Matrix.of fun i k => graphMetric p (L (e i)) (L (e k))))

theorem polarDensity_eq_abs (h : ∀ x y, graphMetric p (L x) (L y) =
    x.1 * y.1 + j ^ 2 * x.2 * y.2) : polarDensity p L = |j| := by
  simp [polarDensity, Matrix.det_fin_two, h, Real.sqrt_sq_eq_abs]

theorem polar_injective_iff (h : ∀ x y, graphMetric p (L x) (L y) =
    x.1 * y.1 + j ^ 2 * x.2 * y.2) : Function.Injective L ↔ j ≠ 0 := by
  constructor
  · intro hi hj
    have hz := h (0, 1) (0, 1)
    simp [hj, graphMetric] at hz
    have he : L (0, 1) = L (0, 0) := by
      rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, map_zero, ← norm_eq_zero]
      nlinarith [sq_nonneg (p (L (0, 1)))]
    simpa using congrArg Prod.snd (hi he)
  · intro hj x y he
    have e₁ := h (1, 0) x
    have e₂ := h (0, 1) x
    rw [he, h] at e₁ e₂
    simp only [one_mul, zero_mul, mul_zero, add_zero, zero_add, mul_one] at e₁ e₂
    exact Prod.ext e₁.symm (mul_left_cancel₀ (pow_ne_zero 2 hj) e₂.symm)

end RemovableSingularityLean.LocalGeometry
