/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOTranslateField
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-!
# Differentiating the translation test fields

§2. The derivatives of the reciprocal vectors contribute
the Christoffel terms. Their normal components vanish against the
vertical Hessian by homogeneity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

open ContinuousLinearMap
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {φ : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

theorem jo_translate_h (hc : ContDiffAt ℝ 2 X x) (hN : ContDiffAt ℝ 1 N x)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x, N x))
    {s : Plane → ℝ} (hs : ContDiffAt ℝ 1 s x) (j : Fin 2) :
    D (fun y => s y * joH F (Z y)) x (b j) =
      D s x (b j) * joH F (Z x) + s x * D (joH F) (Z x) (D X x (b j), D N x (b j)) := by
  have hd := (hc.differentiableAt (by decide)).hasFDerivAt.prodMk
    (hN.differentiableAt one_ne_zero).hasFDerivAt
  have he := (joH_diff hg).hasFDerivAt.comp (f := Z) x hd
  have h := (hs.differentiableAt one_ne_zero).hasFDerivAt.mul he
  change D (s * (joH F ∘ Z)) x (b j) = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, ContinuousLinearMap.prod_apply, Function.comp_apply]
  ring

theorem jo_translate_p (hc : ContDiffAt ℝ 2 X x)
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x, N x))
    (hh : ∀ (z : E3) (t : ℝ), F (X x) (t • z) = |t| * F (X x) z)
    {s : Plane → ℝ} (hs : ContDiffAt ℝ 1 s x) (k i : Fin 2) (v : E3) :
    D (fun y => s y • joP F (Z y) (Y₀ i y)) x (b k) v =
      D s x (b k) * joP F (Z x) (Y₀ i x) v +
      s x * (D (joP F) (Z x) (D X x (b k), D N x (b k)) (Y₀ i x) v -
        ∑ l, ⟪Y₀ i x, D (D X) x (b k) (b l)⟫ * joP F (Z x) (Y₀ l x) v) := by
  have hY := (jo_dual hc hi.self_of_nhds ht.self_of_nhds).1 i
  have hd := (hc.differentiableAt (by decide)).hasFDerivAt.prodMk
    (hN.differentiableAt one_ne_zero).hasFDerivAt
  have he := (joP_diff hg).hasFDerivAt.comp (f := Z) x hd
  have h := (hs.differentiableAt one_ne_zero).hasFDerivAt.smul
    (he.clm_apply (hY.differentiableAt one_ne_zero).hasFDerivAt)
  change D (s • (fun y => (joP F ∘ Z) y (Y₀ i y))) x (b k) v = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, ContinuousLinearMap.prod_apply, Function.comp_apply,
    flip_apply, smulRight_apply, jo_dual_derivative hc hi hn ht hN, map_sub, map_neg, map_sum,
    map_smul, sub_apply, neg_apply, sum_apply, (joP_radial hg hh v).1]
  ring

end RemovableSingularityLean.LocalGeometry
