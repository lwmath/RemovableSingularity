/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.NormNum

/-!
# A scaled radial cutoff

§3. Dilate one fixed bump to obtain a common derivative bound.
The cutoff attains a global extremum on each boundary sphere, so the
derivative vanishes there as well as on both constant regions.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Metric Set

theorem growth_bump :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 0 < r → ∃ f : E3 → ℝ, ContDiff ℝ 1 f ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, ‖x‖ ≤ r / 2 → f x = 1) ∧
      (∀ x, r ≤ ‖x‖ → f x = 0) ∧
      (∀ x, ‖fderiv ℝ f x‖ ≤ D / r) ∧
      ∀ x, (‖x‖ ≤ r / 2 ∨ r ≤ ‖x‖) → fderiv ℝ f x = 0 := by
  let b : ContDiffBump (0 : E3) := ⟨1 / 2,1,by norm_num,by norm_num⟩
  have hc : ContDiff ℝ 1 b := b.contDiff
  obtain ⟨M,hM⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  refine ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro r hr
  let L : E3 →L[ℝ] E3 := r⁻¹ • ContinuousLinearMap.id ℝ E3
  let f := b ∘ L
  have hL (x) : dist (L x) 0 = r⁻¹ * ‖x‖ := by
    rw [dist_zero_right]
    change ‖r⁻¹ • x‖ = _
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hr.le]
  have hb (x) : f x ∈ Icc (0 : ℝ) 1 := ⟨b.nonneg,b.le_one⟩
  have h₁ (x) (hx : ‖x‖ ≤ r / 2) : f x = 1 := by
    apply b.one_of_mem_closedBall
    rw [mem_closedBall,hL,inv_mul_le_iff₀ hr]
    simpa only [b,mul_one_div] using hx
  have h₀ (x) (hx : r ≤ ‖x‖) : f x = 0 := by
    apply b.zero_of_le_dist
    rw [hL,le_inv_mul_iff₀ hr]
    simpa only [b,mul_one] using hx
  refine ⟨f,hc.comp L.contDiff,hb,h₁,h₀,?_,?_⟩
  · intro x
    unfold f
    rw [fderiv_comp _ (hc.differentiable one_ne_zero _) L.differentiableAt,L.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hnorm : ‖L‖ = r⁻¹ := by
      unfold L
      rw [norm_smul,norm_inv,Real.norm_of_nonneg hr.le,ContinuousLinearMap.norm_id,mul_one]
    rw [hnorm,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (inv_nonneg.mpr hr.le)
  intro x hx
  rcases hx with hx|hx
  · exact IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y =>
      (hb y).2.trans_eq (h₁ x hx).symm)
  exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y =>
    (h₀ x hx).trans_le (hb y).1)

end RemovableSingularityLean.RemovalCriteria
