/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVNewtonField
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Weak Newton flux of a weighted covector

§2. Write the divergence against the normal as
antisymmetric first derivatives. Each term uses only one
derivative of the normal.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {X N : Plane → E3} {x : Plane} {w : Plane → ℝ} {B : Plane → E3 →L[ℝ] ℝ}
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

open ContinuousLinearMap

/-- Covector field paired with the differential of the normal. -/
@[expose] noncomputable def svNewtonTest (X : Plane → E3) (w : Plane → ℝ)
    (B : Plane → E3 →L[ℝ] ℝ) (j i : Fin 2) (x : Plane) : E3 →L[ℝ] ℝ :=
  svWeight X w B j x • innerSL ℝ (joDual X i x)

/-- Weak divergence of the Newton tensor acting on a covector,
including the area density of the chart. -/
@[expose] noncomputable def svNewton (X N : Plane → E3) (w : Plane → ℝ)
    (B : Plane → E3 →L[ℝ] ℝ) (x : Plane) : ℝ :=
  ∑ j, ∑ i, (D (svNewtonTest X w B j i) x (b j) (D N x (b i)) -
    D (svNewtonTest X w B j i) x (b i) (D N x (b j)))

theorem sv_newton_smooth (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (ht : ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hw : ContDiffAt ℝ 1 w x) (hB : ContDiffAt ℝ 1 B x) (j i : Fin 2) :
    ContDiffAt ℝ 1 (svNewtonTest X w B j i) x := by
  let I : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  exact (sv_weight_smooth hc hi ht hw hB j).smul
    (I.contDiff.contDiffAt.comp (f := Y₀ i) x ((jo_dual hc hi ht).1 i))

theorem sv_newton_deriv (hc : ContDiffAt ℝ 2 X x)
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hw : ContDiffAt ℝ 1 w x) (hB : ContDiffAt ℝ 1 B x)
    (k j i : Fin 2) {v : E3} (hv : ⟪N x, v⟫ = 0) :
    D (svNewtonTest X w B j i) x (b k) v =
      D (svWeight X w B j) x (b k) * ⟪Y₀ i x, v⟫ -
      svWeight X w B j x * (∑ l, ⟪Y₀ i x, D (D X) x (b k) (b l)⟫ * ⟪Y₀ l x, v⟫) := by
  let I : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  have hY := (jo_dual hc hi.self_of_nhds ht.self_of_nhds).1 i
  have hs := sv_weight_smooth hc hi.self_of_nhds ht.self_of_nhds hw hB j
  have h := (hs.differentiableAt one_ne_zero).hasFDerivAt.smul
    (I.hasFDerivAt.comp x (hY.differentiableAt one_ne_zero).hasFDerivAt)
  change D (svWeight X w B j • (I ∘ Y₀ i)) x (b k) v = _
  have hI (u z : E3) : I u z = ⟪u, z⟫ := rfl
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, Function.comp_apply,
    smulRight_apply, jo_dual_derivative hc hi hn ht hN, hI,
    inner_sub_left, inner_neg_left, sum_inner, real_inner_smul_left, hv]
  ring

end RemovableSingularityLean.LocalGeometry
