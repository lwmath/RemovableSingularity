/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentSection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Height in an orthonormal tangent frame

§2. Express the lifted section as a normal height. The center
has zero height and zero slope. Projection bounds give a uniform
estimate on the graph differential.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature Metric
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S K : Set Space} {x y n : Space} {f : Space → ℝ} {C R L : ℝ}

variable {i : Plane →ₗᵢ[ℝ] Space} {P : Space →L[ℝ] Plane} {m : Space}

variable {F : Plane → Space} {a : Plane}

variable {u : Plane → ℝ}

/-- A scalar graph based at x with horizontal frame i and vertical unit vector n. -/
@[expose] noncomputable def tangentGraph (x : Space) (i : Plane →ₗᵢ[ℝ] Space)
    (n : Space) (u : Plane → ℝ) (a : Plane) : Space :=
  x + (i a + u a • n)

theorem fderiv_tangentGraph_apply (x : Space) (i : Plane →ₗᵢ[ℝ] Space)
    (n : Space) (hu : DifferentiableAt ℝ u a) (v : Plane) :
    fderiv ℝ (tangentGraph x i n u) a v = i v + fderiv ℝ u a v • n := by
  have h := (i.toContinuousLinearMap.hasFDerivAt.add (hu.hasFDerivAt.smul_const n)).const_add x
  exact DFunLike.congr_fun h.fderiv v

theorem differentiableAt_tangentGraph (x : Space) (i : Plane →ₗᵢ[ℝ] Space)
    (n : Space) (hu : DifferentiableAt ℝ u a) :
    DifferentiableAt ℝ (tangentGraph x i n u) a :=
  (i.toContinuousLinearMap.hasFDerivAt.add (hu.hasFDerivAt.smul_const n)).const_add x
    |>.differentiableAt

theorem tangentGraph_height (hp : ∀ v, i (P v) + ⟪n, v⟫ • n = v)
    (hf : ContDiffOn ℝ 2 F (ball 0 R)) (h0 : F 0 = x)
    (hm : ∀ a ∈ ball 0 R, P (F a) - P x = a) :
    ∃ u : Plane → ℝ, u 0 = 0 ∧ ContDiffOn ℝ 2 u (ball 0 R) ∧
      EqOn (tangentGraph x i n u) F (ball 0 R) := by
  refine ⟨fun a => ⟪n, F a - x⟫, by simp [h0],
    contDiffOn_const.inner ℝ (hf.sub contDiffOn_const), ?_⟩
  intro a ha
  have he := hp (F a - x)
  rw [map_sub, hm a ha] at he
  rw [tangentGraph, he, add_sub_cancel]

theorem tangentGraph_slope_zero (hS : embedded_surface S) (hx : x ∈ S)
    (hn : gapBaseNormal S x x = n) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (hu : DifferentiableAt ℝ u 0) (h0 : u 0 = 0)
    (hm : ∀ᶠ z in 𝓝 0, tangentGraph x i n u z ∈ S) :
    fderiv ℝ u 0 = 0 := by
  have he : tangentGraph x i n u 0 = x := by simp [tangentGraph, h0]
  have hunit := hn ▸ norm_gapBaseNormal hS hx
  obtain ⟨f, hf, he'⟩ := exists_tangent_equation hS hx
  have hfn : gapLocalNormal f x = n := (congrFun he'.symm x).trans hn
  ext v
  have h := tangent_normal_deriv_zero (f := f) (by rwa [he])
    (differentiableAt_tangentGraph x i n hu) hm v
  rw [he, hfn, fderiv_tangentGraph_apply x i n hu, inner_add_right, hi,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hunit, one_pow, mul_one, zero_add] at h
  exact h

theorem norm_fderiv_height_le (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (hu : DifferentiableAt ℝ u a) (h : ‖fderiv ℝ (tangentGraph x i n u) a‖ ≤ 4 / 3) :
    ‖fderiv ℝ u a‖ ≤ 4 / 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hb := abs_real_inner_le_norm n (fderiv ℝ (tangentGraph x i n u) a v)
  rw [hn, one_mul] at hb
  have he : ⟪n, fderiv ℝ (tangentGraph x i n u) a v⟫ = fderiv ℝ u a v := by
    rw [fderiv_tangentGraph_apply x i n hu, inner_add_right, hi,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, zero_add]
  rw [he] at hb
  exact hb.trans (((fderiv ℝ (tangentGraph x i n u) a).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)))

end RemovableSingularityLean.LocalGeometry
