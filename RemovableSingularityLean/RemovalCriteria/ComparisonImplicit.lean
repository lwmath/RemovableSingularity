/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Implicit equation for the comparison disk correction

§3. Use the right hand side of the frozen Dirichlet problem
as the unknown. The four operators H are the entries of the Hessian of
its zero-boundary solution. The boundary extension contributes w. At
zero scale and constant height only the frozen contraction survives in
the derivative with respect to the unknown.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology ContinuousLinearMap

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem comparison_implicit [CompleteSpace P] [CompleteSpace X]
    {p : P} (A : Fin 2 → Fin 2 → P × X → X →L[ℝ] X)
    (H : Fin 2 → Fin 2 → X →L[ℝ] X) (w : Fin 2 → Fin 2 → P → X)
    (h : P → ℝ) (b : P × X → X)
    (hA : ∀ j k, ContDiffAt ℝ 1 (A j k) (p, 0))
    (hw : ∀ j k, ContDiffAt ℝ 1 (w j k) p)
    (hh : ContDiffAt ℝ 1 h p) (hb : ContDiffAt ℝ 1 b (p, 0))
    (hw₀ : ∀ j k, w j k p = 0) (hh₀ : h p = 0)
    (hinv : ∀ x, ∑ j, ∑ k, A j k (p, 0) (H j k x) = x) :
    let R := fun q : P × X =>
      (∑ j, ∑ k, A j k q (H j k q.2 + w j k q.1)) - h q.1 • b q
    (fderiv ℝ R (p, 0) ∘L inr ℝ P X) = ContinuousLinearMap.id ℝ X ∧
    ∃ z : P → X, z p = 0 ∧ ContDiffAt ℝ 1 z p ∧
      (∀ᶠ q in 𝓝 p, R (q, z q) = 0) ∧
      ∀ᶠ q in 𝓝 (p, (0 : X)), R q = 0 ↔ z q.1 = q.2 := by
  intro R
  let L := fun j k => (A j k (p, 0)).comp (H j k)
  have he (j k) : HasFDerivAt (fun x => A j k (p, x) (H j k x)) (L j k) 0 := by
    have hc : ContDiffAt ℝ 1 (fun x => A j k (p, x)) (0 : X) :=
      (hA j k).comp (f := fun x => (p, x)) 0 (contDiffAt_const.prodMk contDiffAt_id)
    simpa only [map_zero, add_zero] using!
      (hc.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (H j k).hasFDerivAt
  have heq : ∑ j, ∑ k, L j k = ContinuousLinearMap.id ℝ X := by
    ext x
    simp only [sum_apply, L, comp_apply, id_apply, hinv]
  have h₀ : R (p, 0) = 0 := by simp [R, hw₀, hh₀]
  have hR : ContDiffAt ℝ 1 R (p, 0) := by
    refine ContDiffAt.sub (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => ?_)
      ((hh.comp (p, 0) contDiffAt_fst).smul hb)
    exact (hA j k).clm_apply (((H j k).contDiff.contDiffAt.comp (p, 0) contDiffAt_snd).add
      ((hw j k).comp (p, 0) contDiffAt_fst))
  have hs : HasFDerivAt (fun x => R (p, x)) (ContinuousLinearMap.id ℝ X) 0 := by
    rw [← heq]
    simp only [R, hw₀, hh₀, zero_smul, add_zero, sub_zero]
    exact HasFDerivAt.fun_sum fun j _ => HasFDerivAt.fun_sum fun k _ => he j k
  have hd : (fderiv ℝ R (p, 0) ∘L inr ℝ P X) = ContinuousLinearMap.id ℝ X := by
    have hi : HasFDerivAt (fun x : X => (p, x)) (inr ℝ P X) 0 :=
      (hasFDerivAt_const p 0 (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
    exact ((hR.differentiableAt one_ne_zero).hasFDerivAt.comp (0 : X) hi).unique hs
  have hi : (fderiv ℝ R (p, 0) ∘L inr ℝ P X).IsInvertible := by
    rw [hd]
    exact ⟨ContinuousLinearEquiv.refl ℝ X, rfl⟩
  refine ⟨hd, hR.implicitFunction one_ne_zero hi,
    hR.implicitFunction_apply_self one_ne_zero hi, hR.contDiffAt_implicitFunction one_ne_zero hi,
    ?_, ?_⟩
  · exact (hR.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ hz => hz.trans h₀
  · exact (hR.eventually_apply_eq_iff_implicitFunction one_ne_zero hi).mono fun _ hz =>
      (iff_of_eq (congrArg _ h₀.symm)).trans hz

end RemovableSingularityLean.RemovalCriteria
