/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentHeight
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith

/-!
# Recovering the height Hessian from the shape operator

§2. Differentiate the orthogonality identity in a fixed local
choice of normal. One factor of the graph differential occurs in
each slot. The vertical component stays bounded away from zero.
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

local notation "G" => tangentGraph x i n u

theorem tangentGraph_second (hu : ContDiffAt ℝ 2 u a)
    (hf : defines_surface_at 2 f S (G a)) (hm : ∀ᶠ z in 𝓝 a, G z ∈ S)
    (v w : Plane) :
    fderiv ℝ (fderiv ℝ u) a w v * ⟪gapLocalNormal f (G a), n⟫ =
      -⟪gapTangentialShape S (gapLocalNormal f) (G a) (fderiv ℝ G a w), fderiv ℝ G a v⟫ := by
  let V := fun z => i v + fderiv ℝ u z v • n
  let N := gapLocalNormal f ∘ G
  have hd := hu.differentiableAt (by decide)
  have hg := differentiableAt_tangentGraph x i n hd
  have hN := (hasFDerivWithinAt_gapLocalNormal_shape hm.self_of_nhds hf).comp_hasFDerivAt a
    hg.hasFDerivAt hm
  have hg' := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hV := ((hg'.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v a)).smul_const n).const_add
    (i v)
  have hV' : fderiv ℝ V a w = fderiv ℝ (fderiv ℝ u) a w v • n := by
    rw [show fderiv ℝ V a = _ from hV.fderiv]
    simp
  have hz : (fun z => ⟪N z, V z⟫) =ᶠ[𝓝 a] Function.const Plane (0 : ℝ) := by
    filter_upwards [hu.eventually (by simp), hg.continuousAt.eventually
      (gap_local_normal_eventually hf), hm.eventually_nhds] with z hzu hzf hzm
    have hu' := hzu.differentiableAt (by decide)
    have h := tangent_normal_deriv_zero hzf.2.2.1 (differentiableAt_tangentGraph x i n hu') hzm v
    rw [fderiv_tangentGraph_apply x i n hu'] at h
    exact h
  have he := fderiv_inner_apply ℝ (f := N) (g := V) hN.differentiableAt hV.differentiableAt w
  rw [hz.fderiv_eq, fderiv_const, hV', real_inner_smul_right,
    show fderiv ℝ N a = _ from hN.fderiv, show V a = fderiv ℝ G a v from
      (fderiv_tangentGraph_apply x i n hd v).symm] at he
  exact eq_neg_of_add_eq_zero_left he.symm

/-- A bound for the full operator norm of the graph Hessian. -/
theorem norm_tangentGraph_hessian_le (hS : embedded_surface S) (hu : ContDiffAt ℝ 2 u a)
    (hm : ∀ᶠ z in 𝓝 a, G z ∈ S) (ht : 31 / 32 ≤ tangentCosine S n (G a))
    (hC : 0 ≤ C) (hc : gapBaseCurvature S (G a) ≤ C)
    (hd : ‖fderiv ℝ G a‖ ≤ 4 / 3) :
    ‖fderiv ℝ (fderiv ℝ u) a‖ ≤ 8 * C := by
  obtain ⟨f, hf, he⟩ := exists_tangent_equation hS hm.self_of_nhds
  rw [gapBaseCurvature, he] at hc
  rw [tangentCosine, he] at ht
  have hb (v : Plane) : ‖fderiv ℝ G a v‖ ≤ 2 * ‖v‖ :=
    ((fderiv ℝ G a).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (hd.trans (by norm_num)) (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let A := gapTangentialShape S (gapLocalNormal f) (G a)
  have ha : ‖A (fderiv ℝ G a w)‖ ≤ C * (2 * ‖w‖) :=
    (norm_gapTangentialShape_le _ _ _ _).trans (mul_le_mul hc (hb w) (norm_nonneg _) hC)
  have heq := congrArg abs (tangentGraph_second hu hf hm v w)
  rw [abs_mul, abs_neg] at heq
  have hle := (abs_real_inner_le_norm (A (fderiv ℝ G a w)) (fderiv ℝ G a v)).trans
    (mul_le_mul ha (hb v) (norm_nonneg _) (by positivity))
  rw [Real.norm_eq_abs]
  have hmul := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ |⟪gapLocalNormal f (G a), n⟫| by
    linarith) (abs_nonneg (fderiv ℝ (fderiv ℝ u) a w v))
  rw [heq] at hmul
  linarith only [hmul.trans hle]

end RemovableSingularityLean.LocalGeometry
