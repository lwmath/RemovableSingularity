/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallDensity
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Differentiating the truncated wall flux

§4. The product rule for the divergence produces the
pairing of the original covector with the gradient of the height.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_wall_truncate_jet {T : ℝ → ℝ} {g : Plane → ℝ} {X : Plane → Plane →L[ℝ] ℝ}
    {y : Plane} (hT : ContDiff ℝ 2 T) (hg : ContDiffAt ℝ 1 g y) (hX : ContDiffAt ℝ 1 X y) :
    let v := T ∘ g
    let Y := fun z => deriv T (g z) • X z
    ContDiffAt ℝ 1 v y ∧ ContDiffAt ℝ 1 Y y ∧
      gradient v y = deriv T (g y) • gradient g y ∧
      wallDiv Y y = deriv T (g y) * wallDiv X y + deriv (deriv T) (g y) * X y (gradient g y) := by
  intro v Y
  have hd : ContDiff ℝ 1 (deriv T) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) T from hT)).2.2
  have ht : ContDiff ℝ 1 T := hT.of_le (by norm_num)
  have hc : ContDiffAt ℝ 1 (deriv T ∘ g) y := hd.contDiffAt.comp y hg
  refine ⟨ht.contDiffAt.comp y hg,hc.smul hX,?_,?_⟩
  · have he := ((ht.differentiable one_ne_zero (g y)).hasDerivAt.comp_hasFDerivAt y
      (hg.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    rw [gradient,gradient,show v = T ∘ g from rfl,he,map_smul]
  have he := ((hd.differentiable one_ne_zero (g y)).hasDerivAt.comp_hasFDerivAt y
    (hg.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hsum : (∑ j, fderiv ℝ g y (basis j) * X y (basis j)) = X y (gradient g y) := by
    simpa only [map_sum,map_smul,inner_gradient_right,conj_trivial,smul_eq_mul] using
      congrArg (X y) ((basis).sum_repr' (gradient g y))
  rw [wallDiv,wallDiv,← hsum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : DifferentiableAt ℝ (fun z => X z (basis j)) y :=
    (hX.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  change fderiv ℝ (fun z => (deriv T ∘ g) z * X z (basis j)) y (basis j) = _
  rw [fderiv_fun_mul (hc.differentiableAt one_ne_zero) h,he]
  simp only [add_apply,smul_apply,smul_eq_mul,
    Function.comp_apply]
  ring

end RemovableSingularityLean.OneSidedCurvature
