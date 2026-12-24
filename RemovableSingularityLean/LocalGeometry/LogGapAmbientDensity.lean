/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapEquation
public import RemovableSingularityLean.LocalGeometry.LogGapTangential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Frame independence of the normal graph density

§2. Express both coefficients of the determinant
using traces of the ambient shape map extended by zero on the normal.
The cofactor uses its adjoint. The formulas also work for nonsymmetric
tangent maps.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped RealInnerProductSpace Matrix

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {i : Plane →ₗᵢ[ℝ] Space} {n : Space} {A : Shape} {D : Space →ₗ[ℝ] Space}

/-- Recover an ambient operator from its frame values and its normal kernel. -/
theorem gap_ambient_factor (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (hz : D n = 0) (hd : ∀ v, D (i v) = i (Matrix.toEuclideanLin A v)) :
    D = i.toLinearMap ∘ₗ (A.toEuclideanLin ∘ₗ i.toLinearMap.adjoint) := by
  apply LinearMap.ext
  intro w
  have ht : w - ⟪n, w⟫ • n ∈ i.toContinuousLinearMap.range := by
    rw [gap_frame_range hn hi, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]
  obtain ⟨v, hv⟩ := ht
  change i v = _ at hv
  have hw : w = i v + ⟪n, w⟫ • n := (eq_sub_iff_add_eq.mp hv).symm
  have ha : i.toLinearMap.adjoint n = 0 := by
    apply ext_inner_right ℝ
    intro u
    rw [LinearMap.adjoint_inner_left, inner_zero_left]
    exact hi u
  have hj : i.toLinearMap.adjoint (i v) = v :=
    DFunLike.congr_fun i.adjoint_comp_self' v
  conv_lhs => rw [hw, map_add, hd, map_smul, hz, smul_zero, add_zero]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hw, map_add, hj, map_smul, ha, smul_zero, add_zero]
  rfl

private theorem gap_frame_trace
    (hd : D = i.toLinearMap ∘ₗ (A.toEuclideanLin ∘ₗ i.toLinearMap.adjoint)) :
    LinearMap.trace ℝ Space D = A.trace := by
  rw [hd, LinearMap.trace_comp_comm', LinearMap.comp_assoc, i.adjoint_comp_self',
    LinearMap.comp_id, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

private theorem gap_frame_det_trace
    (hd : D = i.toLinearMap ∘ₗ (A.toEuclideanLin ∘ₗ i.toLinearMap.adjoint)) :
    ((LinearMap.trace ℝ Space D) ^ 2 - LinearMap.trace ℝ Space (D ∘ₗ D)) / 2 = A.det := by
  have H : D ∘ₗ D = i.toLinearMap ∘ₗ ((A * A).toEuclideanLin ∘ₗ i.toLinearMap.adjoint) := by
    have hu : (A * A).toEuclideanLin = A.toEuclideanLin ∘ₗ A.toEuclideanLin :=
      Matrix.toLpLin_mul 2 2 2 A A
    rw [hd, hu]
    have hh (v : Plane) : i.toLinearMap.adjoint (i.toLinearMap v) = v :=
      DFunLike.congr_fun i.adjoint_comp_self' v
    apply LinearMap.ext
    intro w
    simp only [LinearMap.comp_apply, hh]
  rw [gap_frame_trace hd, gap_frame_trace H]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem gap_frame_cofactor_trace (A : Shape) (v : Plane) :
    gapFrameCofactor A v = A.trace • v - A.toEuclideanLin.adjoint v := by
  have he : A.adjugateᵀ = A.trace • (1 : Shape) - Aᵀ := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  change A.adjugateᵀ.toEuclideanLin v = _
  rw [he, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hid : (1 : Shape).toEuclideanLin = LinearMap.id := Matrix.toLpLin_one 2
  rw [hid]
  rfl

/-- The area density as a function of height and ambient slope.
Only its restriction to tangent slopes has geometric significance. -/
@[expose] noncomputable def gapAmbientDensity (G : Space × Space → ℝ)
    (y n : Space) (D : Space →ₗ[ℝ] Space) (q : ℝ × Space) : ℝ :=
  let t := LinearMap.trace ℝ Space D
  let k := (t ^ 2 - LinearMap.trace ℝ Space (D ∘ₗ D)) / 2
  G (y + q.1 • n, (1 + q.1 * t + q.1 ^ 2 * k) • n -
    (q.2 + q.1 • (t • q.2 - D.adjoint q.2)))

/-- The same ambient scalar density restricts to the frame density in
every orthonormal chart, including at the zero height. -/
theorem gapAmbientDensity_frame (G : Space × Space → ℝ) (y : Space)
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0) (hz : D n = 0)
    (hd : ∀ v, D (i v) = i (Matrix.toEuclideanLin A v)) (z : ℝ) (v : Plane) :
    gapAmbientDensity G y n D (z, i v) =
      G (y + z • n, (1 + z • A).det • n - i (gapFrameCofactor (1 + z • A) v)) := by
  have hf := gap_ambient_factor hn hi hz hd
  have ha : D.adjoint (i v) = i (A.toEuclideanLin.adjoint v) := by
    have hj : i.toLinearMap.adjoint (i v) = v :=
      DFunLike.congr_fun i.adjoint_comp_self' v
    rw [hf, LinearMap.adjoint_comp, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
      LinearMap.comp_apply, hj]
    rfl
  unfold gapAmbientDensity
  dsimp only
  rw [gap_frame_det_trace hf, gap_frame_trace hf, gapFrame_det, gapFrame_cofactor_apply,
    gap_frame_cofactor_trace, map_add, map_smul, map_sub, map_smul, ha]

end RemovableSingularityLean.LocalGeometry
