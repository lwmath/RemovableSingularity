/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassGauss
public import RemovableSingularityLean.FiniteGenus.DirectionAreaBase
public import RemovableSingularityLean.OneSidedCurvature.MassPatch
import RemovableSingularityLean.OneSidedCurvature.PatchEquation
import RemovableSingularityLean.LocalGeometry.JOTangent
import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stationary Gauss curvature estimates

§2 and §4. The absolute bound is a pointwise fact for
every embedded surface. For the upper bound, use the stationary equation
in a principal frame and bound the joint Hessian on a fixed compact
set times the unit sphere, before choosing a surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry FiniteGenus
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1

variable {S : Set E3} {x n : E3} {φ ν : Plane → E3}

/-- In a normal chart the matrix of the derivative of the moving normal
is written with the input index first, so the coordinate matrix is its transpose. -/
theorem massGauss_eq_normalMatrix (hs : embedded_surface S) (h : normal_chart S x n φ)
    (hu : ‖ν 0‖ = 1) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, D φ y v⟫ = 0)
    (b : OrthonormalBasis (Fin 2) ℝ Plane) :
    massGauss S x = (normalMatrix φ ν b).det := by
  let A := (D φ 0).adjoint.comp (D ν 0)
  have he (v w : Plane) : ⟪A v, w⟫ = ⟪D ν 0 v, D φ 0 w⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  obtain ⟨i,hi,_⟩ := h.2.2.2.2.2.1
  have hinj : Function.Injective (D φ 0) := fun v w hvw =>
    i.injective (by rw [← hi, ← hi, hvw])
  have hm := massGauss_eq_det hs h.2.2.2.1 h.2.2.1 hinj hu ht.self_of_nhds (B := A)
    (fun v w => by rw [hi, hi, i.inner_map_map, he, jo_shape_entry h.2.2.1 hd ht])
  rw [h.2.1] at hm
  have hb : normalMatrix φ ν b =
      (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap).transpose := by
    ext j k
    rw [normalMatrix, Matrix.of_apply, ← he, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis, real_inner_comm]
    rfl
  rw [hb, Matrix.det_transpose, LinearMap.det_toMatrix]
  exact hm

/-- The arithmetic bound on the two principal curvatures needs no stationarity. -/
theorem mass_gauss_abs_le (hs : embedded_surface S) (hx : x ∈ S) :
    |massGauss S x| ≤ gapBaseCurvature S x ^ 2 / 2 := by
  obtain ⟨n,φ,h⟩ := exists_normal_chart hs hx
  obtain ⟨ν,_,hd,hu,ht⟩ := h.oriented_normal hs
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hd' := hd.differentiableAt one_ne_zero
  rw [massGauss_eq_normalMatrix hs h hu.self_of_nhds hd' ht b,
    h.gapBaseCurvature_sq hs hu.self_of_nhds hd' ht b, Matrix.det_fin_two, abs_le]
  let A := normalMatrix φ ν b
  simp only [Fin.sum_univ_two]
  constructor
  · linarith only [sq_nonneg (A 0 0 + A 1 1), sq_nonneg (A 0 1 - A 1 0)]
  · linarith only [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]

variable {F : E3 → E3 → ℝ} {l : ℝ}

/-- The fixed set can be the closed unit ball if the integrand is regular
there. The stationary equation is used only at interior points. -/
theorem mass_gauss_bound_on {K : Set E3} (hK : IsCompact K) (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U ∪ K, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) :
    ∃ H c : ℝ, 0 ≤ H ∧ 0 < c ∧
      ∀ {S : Set E3}, embedded_surface S → massStationary F S →
      ∀ x ∈ S, x ∈ U ∩ K → massGauss S x ≤ H - c * gapBaseCurvature S x ^ 2 := by
  have hc : ContinuousOn (D (D (Function.uncurry F))) (K ×ˢ sphere (0 : E3) 1) := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    have hz' := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz).trans_ne one_ne_zero)
    have h := hf y (Or.inr hy) z hz'
    exact (((h.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1)
      (by decide)).continuousAt).continuousWithinAt
  obtain ⟨L,hL⟩ := (hK.prod (isCompact_sphere (0 : E3) 1)).exists_bound_of_continuousOn
    (f := D (D (Function.uncurry F))) hc
  let M := max 1 L
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨(3 * M) ^ 2 / (2 * l ^ 2), l / (2 * M), by positivity, by positivity, ?_⟩
  intro S hs hstat x hx hx'
  obtain ⟨n,φ,h⟩ := exists_normal_chart hs hx
  obtain ⟨ν,hν,hd,hu,ht⟩ := h.oriented_normal hs
  have hd' := hd.differentiableAt one_ne_zero
  have hg := hf x (Or.inl hx'.1) n (norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero))
  have h₂ : ‖D (D (Function.uncurry F)) (x,n)‖ ≤ M :=
    (hL (x,n) ⟨hx'.2,mem_sphere_zero_iff_norm.mpr h.1⟩).trans (le_max_right _ _)
  have hP (v) (hv : ⟪n,v⟫ = 0) : l * ‖v‖ ^ 2 ≤ D (D (F x)) n v v ∧
      D (D (F x)) n v v ≤ M * ‖v‖ ^ 2 := by
    refine ⟨hell x hx'.1 n h.1 v hv, ?_⟩
    rw [sq, ← mul_assoc]
    exact (le_abs_self _).trans (joP_bound hg h₂ v v)
  obtain ⟨W,hW,hxW,hw⟩ := hstat x ⟨hx,hx'.1⟩
  obtain ⟨b,hb'⟩ := stationary_shape_bound_on hs h hx'.1 hν hd' ht hl hb hh
    (fun y hy z hz => (hf y (Or.inl hy) z hz).of_le (by decide))
    hP hW hw hxW (joH_bound hg h₂)
  rw [massGauss_eq_normalMatrix hs h hu.self_of_nhds hd' ht b,
    h.gapBaseCurvature_sq hs hu.self_of_nhds hd' ht b]
  exact hb'

/-- A single ceiling works for every compact subwindow of the half ball
and every stationary surface with the prescribed data. -/
theorem mass_gauss_bound (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ {S : Set E3}, embedded_surface S → massStationary F S →
      ∀ x ∈ S, x ∈ closedBall 0 (1 / 2) →
        massGauss S x ≤ H ∧ |massGauss S x| ≤ gapBaseCurvature S x ^ 2 := by
  have hk : closedBall (0 : E3) (1 / 2) ⊆ U := closedBall_subset_ball (by norm_num)
  obtain ⟨H,c,hH,hc,h⟩ := mass_gauss_bound_on (isCompact_closedBall 0 (1 / 2)) hl hb hh
    (fun y hy => hf y ((union_subset Subset.rfl hk) hy)) hell
  refine ⟨H,hH,?_⟩
  intro S hs hstat x hx hx'
  exact ⟨(h hs hstat x hx ⟨hk hx',hx'⟩).trans (sub_le_self _ (mul_nonneg hc.le (sq_nonneg _))),
    (mass_gauss_abs_le hs hx).trans (half_le_self (sq_nonneg _))⟩

end RemovableSingularityLean.OneSidedCurvature
