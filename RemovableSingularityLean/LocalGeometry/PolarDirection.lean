/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphBasis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-!
# Angular initial data for the geodesic spray

§2. Rotate in the orthonormal coordinates of the graph tangent
plane, then apply the fixed frame at the center.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


@[expose] noncomputable def rayDirection (a b : E) (θ : ℝ) : E :=
  Real.cos θ • a + Real.sin θ • b

@[expose] noncomputable def rayTransverse (a b : E) (θ : ℝ) : E :=
  -Real.sin θ • a + Real.cos θ • b

omit [FiniteDimensional ℝ E] in
theorem ray_orthonormal {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) (θ : ℝ) :
    ‖rayDirection a b θ‖ = 1 ∧ ‖rayTransverse a b θ‖ = 1 ∧
      ⟪rayDirection a b θ, rayTransverse a b θ⟫ = 0 := by
  have hba := (real_inner_comm a b).trans hab
  have h (x y z w : ℝ) : ⟪x • a + y • b, z • a + w • b⟫ = x * z + y * w := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hab, hba, real_inner_self_eq_norm_sq, ha, hb]
    ring
  have hu (v : E) (hv : ⟪v, v⟫ = 1) : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hv
    nlinarith [norm_nonneg v]
  unfold rayDirection rayTransverse
  refine ⟨hu _ ?_, hu _ ?_, ?_⟩ <;> rw [h] <;> nlinarith [Real.sin_sq_add_cos_sq θ]

@[expose] noncomputable def rayInitial (u : E → ℝ) (x a b : E) (θ : ℝ) : E × E :=
  (x, graphBasis (fderiv ℝ u x) (rayDirection a b θ))

theorem hasDerivAt_rayInitial (u : E → ℝ) (x a b : E) (θ : ℝ) :
    HasDerivAt (rayInitial u x a b)
      (0, graphBasis (fderiv ℝ u x) (rayTransverse a b θ)) θ := by
  have h : HasDerivAt (rayDirection a b) (rayTransverse a b θ) θ :=
    ((Real.hasDerivAt_cos θ).smul_const a).add ((Real.hasDerivAt_sin θ).smul_const b)
  exact (hasDerivAt_const θ x).prodMk
    ((graphBasis (fderiv ℝ u x)).hasFDerivAt.comp_hasDerivAt θ h)

theorem contDiff_rayInitial (u : E → ℝ) (x a b : E) :
    ContDiff ℝ 1 (rayInitial u x a b) :=
  contDiff_const.prodMk ((graphBasis (fderiv ℝ u x)).contDiff.comp
    ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)))

end RemovableSingularityLean.LocalGeometry
