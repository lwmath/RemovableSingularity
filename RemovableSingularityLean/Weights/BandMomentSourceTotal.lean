/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentSourcePhysical
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Summing the source and derivative costs

§7. The three coefficients below are the contributions
from the field, ordinary energy and the two residuals. The sharper residual estimate uses the squared test in
place of the full ordinary energy. The additive costs enter only the constant term of the derivative estimate.
-/

public section

namespace RemovableSingularityLean.Weights

open MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux

local notation "μ" => surfaceMeasure E3

theorem band_moment_source_total {b K C J M C' U V L₂ v₀ B η m C₀ C₅ : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hC' : 0 ≤ C') (hU : 0 ≤ U) (hV : 0 ≤ V) (hL₂ : 0 ≤ L₂) (hv : 0 ≤ v₀)
    (hm : 0 ≤ m) {N : Finset ℕ} {S : ℕ → Set E3} {f A W H L L' E G : ℕ → E3 → ℝ} :
    let total := fun g : ℕ → E3 → ℝ => ∑ n ∈ N, ∫ x in S n, g n x ∂μ
    let Q := B + η^2*m
    let a := 4*C'*M + U
    let w := 4*C'*((2*b^2*C)*C + b^2*K*(J+C)) + V
    let r := C'*(4*(1+b^2*K)+1)
    let L₁ := a + w*L₂ + r*v₀
    let C₄ := w*C₅ + r*C₀
    (∀ n ∈ N, (∫ x in S n, H n x ∂μ) ≤ C*(∫ x in S n, W n x ∂μ) + ∫ x in S n, L n x ∂μ) →
    (∀ n ∈ N, (∫ x in S n, H n x ∂μ) ≤ C*(∫ x in S n, f n x^2 ∂μ) + ∫ x in S n, L n x ∂μ) →
    (∀ n ∈ N, (∫ x in S n, E n x ∂μ) ≤
      4*(M*(∫ x in S n, A n x ∂μ) + (2*b^2*C)*C*(∫ x in S n, W n x ∂μ) +
        b^2*K*(J*(∫ x in S n, W n x ∂μ) + ∫ x in S n, H n x ∂μ) + ∫ x in S n, L n x ∂μ) +
        ∫ x in S n, L' n x ∂μ) →
    (∀ n ∈ N, (∫ x in S n, G n x ∂μ) ≤ C'*(∫ x in S n, E n x ∂μ) +
      U*(∫ x in S n, A n x ∂μ) + V*(∫ x in S n, W n x ∂μ)) →
    total A = B → total W ≤ L₂*Q + C₅ → total (fun n x => f n x^2) ≤ v₀*Q + C₀ →
    total L ≤ v₀*Q + C₀ → total L' ≤ v₀*Q + C₀ →
      total H ≤ (C+1)*v₀*Q + (C+1)*C₀ ∧ 0 ≤ L₁ ∧ total G ≤ L₁*Q + C₄ := by
  intro total Q a w r L₁ C₄ hH hF hE hG hA hW hf hL hL'
  have htH : total H ≤ C*total W + total L := by
    unfold total
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hH
  have htF : total H ≤ C*total (fun n x => f n x^2) + total L := by
    unfold total
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hF
  have htE : total E ≤ 4*(M*B + (2*b^2*C)*C*total W +
      b^2*K*(J*total W + total H) + total L) + total L' := by
    rw [← hA]
    unfold total
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hE
  have htG : total G ≤ C'*total E + U*B + V*total W := by
    rw [← hA]
    unfold total
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hG
  have ha : 0 ≤ a := by unfold a; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hb : B ≤ Q := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hm)
  refine ⟨?_,by unfold L₁; positivity,?_⟩
  · linarith only [htF,hL,mul_le_mul_of_nonneg_left hf hC]
  have hmid : total G ≤ a*B + w*total W + r*(v₀*Q+C₀) := by
    unfold a w r
    linarith only [htG,mul_le_mul_of_nonneg_left htE hC',
      mul_le_mul_of_nonneg_left htH (by positivity : 0 ≤ 4*C'*(b^2*K)),
      mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 4*C'*(1+b^2*K)),
      mul_le_mul_of_nonneg_left hL' hC']
  unfold L₁ C₄
  linarith only [hmid,mul_le_mul_of_nonneg_left hb ha,mul_le_mul_of_nonneg_left hW hw]

end RemovableSingularityLean.Weights
