/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonOperator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linearization at a constant comparison disk

At zero scale the forcing vanishes. The principal coefficients at every
constant height are the restriction of the same vertical Hessian to the
horizontal frame. Along a differentiable variation the derivative of the
coefficient multiplies the zero Hessian of the constant disk.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e₂" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {F : E3 → E3 → ℝ} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}

/-- One symmetric matrix works for every base point and constant height. -/
theorem comparison_frozen {l : ℝ} (_hn : ‖n‖ = 1) (hi : ∀ y, ⟪n, i y⟫ = 0)
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (0, n))
    (hell : ∀ w, ⟪n, w⟫ = 0 → l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F 0)) n w w) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ j k, A j k = A k j) ∧
      (∀ w : Plane, l * ‖w‖ ^ 2 ≤ ∑ j, ∑ k, A j k * w j * w k) ∧
      (∀ (y : Plane) (t : ℝ) (p : Plane), comparisonB F 0 n i.toContinuousLinearMap y t p = 0) ∧
      (∀ y t j k, comparisonA F 0 n i.toContinuousLinearMap y t 0 j k = A j k) := by
  let P := fderiv ℝ (fderiv ℝ (F 0)) n
  let A := Matrix.of fun j k => P (i (e₂ j)) (i (e₂ k))
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · have hc : ContDiffAt ℝ 3 (F 0) n :=
      hF.comp (f := fun z : E3 => ((0 : E3), z)) n (contDiffAt_const.prodMk contDiffAt_id)
    exact fun j k => hc.isSymmSndFDerivAt (by norm_num) (i (e₂ j)) (i (e₂ k))
  · intro w
    have h := hell (i w) (hi w)
    rw [i.norm_map] at h
    refine h.trans_eq ?_
    change P (i w) (i w) = ∑ j, ∑ k, P (i (e₂ j)) (i (e₂ k)) * w j * w k
    conv => lhs; rw [← (e₂).sum_repr w, map_sum, map_sum P, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_smul, smul_apply, smul_eq_mul, EuclideanSpace.basisFun_repr]
    ring
  · intro y t p
    exact zero_mul _
  · intro y t j k
    simp only [comparisonA, zero_smul, map_zero, sub_zero]
    rfl

private theorem comparison_entry_derivative {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ → ℝ} {H : ℝ → E} (ha : DifferentiableAt ℝ a 0)
    (hH : DifferentiableAt ℝ H 0) (hH₀ : H 0 = 0) (L : E →L[ℝ] ℝ) :
    HasDerivAt (fun s => a s * L (H s)) (a 0 * L (deriv H 0)) 0 := by
  have he := L.hasFDerivAt.comp_hasDerivAt (f := H) 0 hH.hasDerivAt
  simpa only [Function.comp_apply, hH₀, map_zero, mul_zero, zero_add]
    using ha.hasDerivAt.fun_mul he

private theorem comparison_entry_path (hF : ContDiffAt ℝ 3 (Function.uncurry F) (0, n))
    (y : Plane) (t : ℝ) {p : ℝ → Plane} (hp : DifferentiableAt ℝ p 0) (hp₀ : p 0 = 0)
    (j k : Fin 2) :
    DifferentiableAt ℝ (fun s => comparisonA F 0 n i.toContinuousLinearMap y t (p s) j k) 0 := by
  have hc := (comparison_coefficients (F := F) (x := p 0) (h := fun _ => 0)
    (n := fun _ => n) (i := fun _ => i.toContinuousLinearMap) (y := fun _ => y)
    (u := fun _ => t) (p := id) contDiffAt_const contDiffAt_const contDiffAt_const
    contDiffAt_const contDiffAt_const contDiffAt_id (by
      simpa only [zero_smul, id_eq, hp₀, map_zero, sub_zero] using hF)).1
  exact ((hc j k).differentiableAt one_ne_zero).comp 0 hp

/-- Differentiate the principal part along a path with vanishing initial slope and Hessian. -/
theorem comparison_frozen_derivative {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (0, n))
    (hA : ∀ y t j k, comparisonA F 0 n i.toContinuousLinearMap y t 0 j k = A j k)
    (y : Plane) (t : ℝ) {p : ℝ → Plane} {H : ℝ → Plane →L[ℝ] Plane →L[ℝ] ℝ}
    (hp : DifferentiableAt ℝ p 0) (hH : DifferentiableAt ℝ H 0)
    (hp₀ : p 0 = 0) (hH₀ : H 0 = 0) :
    HasDerivAt (fun s => ∑ j, ∑ k, comparisonA F 0 n i.toContinuousLinearMap y t (p s) j k *
      H s (e₂ j) (e₂ k)) (∑ j, ∑ k, A j k * deriv H 0 (e₂ j) (e₂ k)) 0 := by
  have he (j k : Fin 2) : HasDerivAt
      (fun s => comparisonA F 0 n i.toContinuousLinearMap y t (p s) j k * H s (e₂ j) (e₂ k))
      (A j k * deriv H 0 (e₂ j) (e₂ k)) 0 := by
    let L : (Plane →L[ℝ] Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (e₂ k)).comp
        (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) (e₂ j))
    have h := comparison_entry_derivative (H := H)
      (comparison_entry_path (i := i) hF y t hp hp₀ j k) hH hH₀ L
    rw [hp₀, hA] at h
    exact h
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ => he j k

end RemovableSingularityLean.RemovalCriteria
