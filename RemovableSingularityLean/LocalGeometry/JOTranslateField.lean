/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOAreaFrame
public import RemovableSingularityLean.LocalGeometry.JOArea
public import RemovableSingularityLean.LocalGeometry.JOJoint
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Coordinate test fields for horizontal translations

§2. Multiply the test by the area and the coefficients
of the tangential translation. Only C¹ regularity of these weights
and the contracted vertical Hessian is needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- Weighted translation component used for the weak differentiation. -/
@[expose] noncomputable def joWeight (X : Plane → E3) (a : E3) (φ : Plane → ℝ)
    (j : Fin 2) (x : Plane) : ℝ :=
  joArea X x * φ x * ⟪joDual X j x, a⟫

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {φ : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

theorem jo_weight_smooth (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (ht : ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (a : E3) (hφ : ContDiff ℝ 1 φ) (j : Fin 2) : ContDiffAt ℝ 1 (joWeight X a φ j) x :=
  ((jo_area_smooth hc hi).mul hφ.contDiffAt).mul
    (((jo_dual hc hi ht).1 j).inner ℝ contDiffAt_const)

theorem jo_weight_deriv (hc : ContDiffAt ℝ 2 X x)
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (a : E3) (hφ : ContDiff ℝ 1 φ) (i j : Fin 2) :
    D (joWeight X a φ j) x (b i) =
      (ρ x * (∑ k, ⟪Y₀ k x, D (D X) x (b i) (b k)⟫) * φ x + ρ x * D φ x (b i)) * ⟪Y₀ j x, a⟫ +
      ρ x * φ x * (-(∑ k, ⟪Y₀ j x, D (D X) x (b i) (b k)⟫ * ⟪Y₀ k x, a⟫) -
        ⟪Y₀ j x, D N x (b i)⟫ * ⟪a, N x⟫) := by
  obtain ⟨hY, hy, hd⟩ := jo_dual hc hi.self_of_nhds ht.self_of_nhds
  obtain ⟨_, hb, hρ⟩ := jo_area (Y := Y₀) hc hn ht.self_of_nhds hy hd
  have hb' := hb.differentiableAt one_ne_zero
  have hφ' := hφ.differentiable one_ne_zero x
  have hw := ((hY j).differentiableAt one_ne_zero).hasFDerivAt.inner ℝ
    (hasFDerivAt_const (𝕜 := ℝ) a x)
  unfold joWeight
  rw [fderiv_fun_mul (hb'.fun_mul hφ') hw.differentiableAt, fderiv_fun_mul hb' hφ']
  simp only [add_apply, smul_apply, smul_eq_mul, hρ,
    fderiv_inner_apply ℝ ((hY j).differentiableAt one_ne_zero) (differentiableAt_const a),
    fderiv_const_apply, zero_apply, inner_zero_right, zero_add,
    jo_dual_derivative hc hi hn ht hN, inner_sub_left, inner_neg_left, sum_inner,
    real_inner_smul_left, real_inner_comm _ a]
  ring

theorem jo_fields_smooth (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (ht : ∀ i, ⟪N x, D X x (b i)⟫ = 0) (hN : ContDiffAt ℝ 1 N x)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x, N x)) :
    ContDiffAt ℝ 1 (fun y => joH F (Z y)) x ∧
    ∀ i, ContDiffAt ℝ 1 (fun y => joP F (Z y) (Y₀ i y)) x := by
  have h := RemovalCriteria.white_coefficients_smooth hg
  have hZ : ContDiffAt ℝ 1 Z x := (hc.of_le (by decide)).prodMk hN
  have hP : ContDiffAt ℝ 1 (joP F) (Z x) := h.fst
  have hH : ContDiffAt ℝ 1 (joH F) (Z x) := h.snd
  exact ⟨hH.comp (f := Z) x hZ, fun i =>
    (hP.comp (f := Z) x hZ).clm_apply ((jo_dual hc hi ht).1 i)⟩

end RemovableSingularityLean.LocalGeometry
