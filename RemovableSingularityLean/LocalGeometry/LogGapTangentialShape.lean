/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapTangential
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Shape operator from the comparison displacement

§2. On the positive locus the normalized displacement
orients the surface. Differentiate that normal on the surface and extend
the shape operator by zero in the normal direction. Its ambient sum of
squared column lengths gives exactly the Frobenius norm squared of the
two-dimensional shape matrix in an orthonormal tangent frame.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace InnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {S : Set Space} {s : Set Plane} {X : Plane → Space} {x : Plane}
  {P : Space →L[ℝ] Plane} {p n : Space} {i : Plane →ₗᵢ[ℝ] Space}
  {e : Plane ≃L[ℝ] Plane} {d : Space → Space} {A : Shape}

/-- The derivative of the oriented unit normal after projection onto the
tangent plane. The geometric interpretation applies where the displacement
is nonzero and normal. -/
@[expose] noncomputable def gapTangentialShape (S : Set Space) (d : Space → Space)
    (y : Space) : Space →L[ℝ] Space :=
  let n := NormedSpace.normalize (d y)
  (fderivWithin ℝ (fun z => NormedSpace.normalize (d z)) S y).comp
    (ContinuousLinearMap.id ℝ Space - (innerSL ℝ n).smulRight n)

/-- Hilbert–Schmidt norm of the extended shape operator on the positive locus. -/
@[expose] noncomputable def gapTangentialCurvature (S : Set Space) (d : Space → Space)
    (y : Space) : ℝ :=
  √(∑ j, ‖gapTangentialShape S d y (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2)

theorem gapTangentialShape_apply (S : Set Space) (d : Space → Space) (y v : Space) :
    let n := NormedSpace.normalize (d y)
    gapTangentialShape S d y v =
      fderivWithin ℝ (fun z => NormedSpace.normalize (d z)) S y (v - ⟪n, v⟫ • n) := rfl

/-- The extension kills the chosen unit normal. -/
theorem gapTangentialShape_normal {y : Space} (hn : ‖NormedSpace.normalize (d y)‖ = 1) :
    gapTangentialShape S d y (NormedSpace.normalize (d y)) = 0 := by
  simp only [gapTangentialShape_apply, real_inner_self_eq_norm_sq, hn, one_pow, one_smul,
    sub_self, map_zero]

/-- On tangent vectors the ambient operator acts by the shape matrix in
the orthonormal frame. -/
theorem gapTangentialShape_chart (hs : IsOpen s) (hx : x ∈ s) (hX : MapsTo X s S)
    (hP : ∀ u ∈ s, P (X u - p) = u) (hcov : X '' s ∈ 𝓝[S] (X x))
    (hdX : HasFDerivAt X (i.toContinuousLinearMap.comp e.toContinuousLinearMap) x)
    (hi : ∀ v, ⟪NormedSpace.normalize (d (X x)), i v⟫ = 0)
    (hdn : HasFDerivAt (fun u => NormedSpace.normalize (d (X u)))
      (i.toContinuousLinearMap.comp
        ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp e.toContinuousLinearMap)) x)
    (v : Plane) :
    gapTangentialShape S d (X x) (i v) = i (A.toEuclideanLin v) := by
  simp only [gapTangentialShape_apply, hi, zero_smul, sub_zero]
  let g := fun z => NormedSpace.normalize (d z)
  rw [fderivWithin_gap_chart (g := g) hs hx hX hP hcov hdX hdn.differentiableAt v]
  change fderiv ℝ (fun u => NormedSpace.normalize (d (X u))) x (e.symm v) = _
  rw [hdn.fderiv]
  change i (A.toEuclideanLin (e (e.symm v))) = _
  rw [e.apply_symm_apply]

private theorem gap_shape_sum_sq {D : Space →L[ℝ] Space}
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0) (hD : D n = 0) :
    ∑ j, ‖D (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2 =
      ∑ j, ‖D (i (EuclideanSpace.basisFun (Fin 2) ℝ j))‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let c := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (w : Space) : ∑ j, ⟪D (c j), w⟫ ^ 2 = ∑ j, ⟪D (i (b j)), w⟫ ^ 2 := by
    have hm : D.adjoint w ∈ i.toContinuousLinearMap.range := by
      rw [gap_frame_range hn hi, Submodule.mem_orthogonal_singleton_iff_inner_right,
        D.adjoint_inner_right, hD, inner_zero_left]
    obtain ⟨v, hv⟩ := hm
    change i v = _ at hv
    simp_rw [← D.adjoint_inner_right, c.sum_sq_inner_right, ← hv,
      i.inner_map_map, b.sum_sq_inner_right, i.norm_map]
  simp_rw [← c.sum_sq_inner_left]
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin 2)]
  exact Finset.sum_congr rfl fun j _ => he (c j)

private theorem gap_shape_matrix_norm (A : Shape) :
    √(∑ j, ‖A.toEuclideanLin (EuclideanSpace.basisFun (Fin 2) ℝ j)‖ ^ 2) = ‖A‖ := by
  have hcol (j k : Fin 2) :
      A.toEuclideanLin (EuclideanSpace.basisFun (Fin 2) ℝ j) k = A k j := by
    change A.toLpLin 2 2 (EuclideanSpace.basisFun (Fin 2) ℝ j) k = _
    rw [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Matrix.mulVec_single_one]
    rfl
  simp only [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two,
    Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq, hcol]
  rw [Finset.sum_comm]

/-- The curvature in the cutoff energy is independent of the surface chart. -/
theorem gapTangentialCurvature_chart (hs : IsOpen s) (hx : x ∈ s) (hX : MapsTo X s S)
    (hP : ∀ u ∈ s, P (X u - p) = u) (hcov : X '' s ∈ 𝓝[S] (X x))
    (hdX : HasFDerivAt X (i.toContinuousLinearMap.comp e.toContinuousLinearMap) x)
    (hn : ‖NormedSpace.normalize (d (X x))‖ = 1)
    (hi : ∀ v, ⟪NormedSpace.normalize (d (X x)), i v⟫ = 0)
    (hdn : HasFDerivAt (fun u => NormedSpace.normalize (d (X u)))
      (i.toContinuousLinearMap.comp
        ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp e.toContinuousLinearMap)) x) :
    gapTangentialCurvature S d (X x) = ‖A‖ := by
  rw [gapTangentialCurvature, gap_shape_sum_sq hn hi (gapTangentialShape_normal hn)]
  simp_rw [gapTangentialShape_chart hs hx hX hP hcov hdX hi hdn, i.norm_map]
  exact gap_shape_matrix_norm A

end RemovableSingularityLean.LocalGeometry
