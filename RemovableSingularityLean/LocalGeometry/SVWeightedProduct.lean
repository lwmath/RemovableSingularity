/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVFlux
import RemovableSingularityLean.LocalGeometry.SVPairField
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Product rule for the variation fluxes

§2. A scalar localization weight contributes a term
linear in its surface gradient. No derivatives of the shape
operator are needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

/-- Pair the localization gradient with the mixed and Newton fluxes. -/
@[expose] noncomputable def svCorrection (F : E3 → E3 → ℝ) (z : E3 × E3)
    (A : E3 →L[ℝ] E3) (f : Fin 2 → E3) (g : E3) :=
  svC F z g + svB F z ((∑ i, ⟪f i, A (f i)⟫) • g - A g)

variable {w : Plane → ℝ}

theorem sv_grad_mul (hw : ContDiffAt ℝ 1 w x) (hu : ContDiffAt ℝ 1 u x) :
    svGrad X (w * u) x = w x • svGrad X u x + u x • svGrad X w x := by
  have hd := (hw.differentiableAt one_ne_zero).hasFDerivAt.mul
    (hu.differentiableAt one_ne_zero).hasFDerivAt
  have h (i) : D (w * u) x (b i) = w x * D u x (b i) + u x * D w x (b i) := by
    rw [hd.fderiv]
    simp
  simp only [svGrad, h, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

theorem sv_weighted_product {A : E3 →L[ℝ] E3} {f : Fin 2 → E3}
    (hc : ContDiffAt ℝ 2 X x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hz : A (N x) = 0)
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪N x, f i⟫ = 0)
    (hw : ContDiffAt ℝ 1 w x) (hu : ContDiffAt ℝ 1 u x) :
    (∑ j, D (svWeight X (w * u) (svC F ∘ Z) j) x (b j)) +
      svNewton X N (w * u) (svB F ∘ Z) x =
      w x * ((∑ j, D (svWeight X u (svC F ∘ Z) j) x (b j)) +
        svNewton X N u (svB F ∘ Z) x) +
        ρ x * u x * svCorrection F (Z x) A f (svGrad X w x) := by
  have hZ : ContDiffAt ℝ 1 Z x := (hc.of_le (by decide)).prodMk hN
  have hB := (sv_fields hg).1.comp x hZ
  have hC := (sv_fields hg).2.comp x hZ
  have hd (B : Plane → E3 →L[ℝ] ℝ) (i) :
      ((D B x).comp (svLift X x)) (D X x (b i)) = D B x (b i) := by
    rw [ContinuousLinearMap.comp_apply, sv_lift_basis hc hi.self_of_nhds ht.self_of_nhds]
  have hp : ContDiffAt ℝ 1 (w * u) x := hw.mul hu
  rw [sv_div_point hc hi hN hn ht hT hf htf hp hC (hd _),
    sv_newton_point hc hi hN hn ht hT hA hz hf htf hp hB (hd _),
    sv_div_point hc hi hN hn ht hT hf htf hu hC (hd _),
    sv_newton_point hc hi hN hn ht hT hA hz hf htf hu hB (hd _)]
  have hfold (v : Plane → ℝ) : (∑ i, D v x (b i) • Y₀ i x) = svGrad X v x := rfl
  simp only [hfold, svCorrection, Pi.mul_apply, sv_grad_mul hw hu, Function.comp_apply,
    map_add, map_sub, map_smul, smul_eq_mul]
  ring

end RemovableSingularityLean.LocalGeometry
