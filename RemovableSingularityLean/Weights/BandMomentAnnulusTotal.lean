/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentArea
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Radial, cutoff and residual costs for the first test

§7. Use t = v in the joint bound for the two residuals.
The first one then costs at most half the prescribed amount plus one.
Reserve the other half for the constant lower bound on the potential.
The same cutoff tolerance works for the radial derivative.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux

local notation "μ" => surfaceMeasure E3

theorem band_moment_annulus_total {J C v B η m Cc : ℝ} (hJ : 0 ≤ J)
    (hC : 0 ≤ C) (hv : 0 < v) (hB : 0 ≤ B) (hm : 0 ≤ m)
    {N : Finset ℕ} {S : ℕ → Set E3} {f a s r H : ℕ → E3 → ℝ} :
    let V := fun n x => (f n x/‖x‖)^2 + (a n x)^2
    let G := fun n x => f n x^2 * (|r n x| + s n x^2*|r n x|^2)
    let L := fun n x => f n x^2 * (C + |r n x|)
    let total := fun g : ℕ → E3 → ℝ => ∑ n ∈ N, ∫ x in S n, g n x ∂μ
    let v₀ := v / (2*(1+C+8*J))
    (∀ n ∈ N, MeasurableSet (S n) ∧ (∀ x ∈ S n, 0 < ‖x‖ ∧ ‖x‖ ≤ 1) ∧
      AEMeasurable (L n) ((μ).restrict (S n)) ∧
      IntegrableOn (V n) (S n) μ ∧ IntegrableOn (G n) (S n) μ ∧
      (∫ x in S n, H n x ∂μ) ≤ 8*J*(∫ x in S n, V n x ∂μ)) →
    total G ≤ v/2*η^2*m + 1 → total V ≤ v₀*η^2*m + Cc →
      (∀ n ∈ N, IntegrableOn (L n) (S n) μ) ∧
      total L ≤ v*(B + η^2*m) + (C*Cc+1) ∧
      total H ≤ v*(B + η^2*m) + 8*J*Cc := by
  intro V G L total v₀ h hG hV
  have hres (n) (hn : n ∈ N) : IntegrableOn (L n) (S n) μ ∧
      (∫ x in S n, L n x ∂μ) ≤ C*(∫ x in S n, V n x ∂μ) + ∫ x in S n, G n x ∂μ := by
    obtain ⟨hs,hx,hL,hi,hg,_⟩ := h n hn
    have hu : ∀ᵐ x ∂(μ).restrict (S n), ‖L n x‖ ≤ C*V n x + G n x := by
      filter_upwards [ae_restrict_mem hs] with x hx'
      obtain ⟨hx₀,hx₁⟩ := hx x hx'
      have hf : f n x^2 ≤ V n x := by
        unfold V
        rw [div_pow]
        exact (le_div_self (sq_nonneg _) (by positivity)
          (pow_le_one₀ hx₀.le hx₁)).trans (le_add_of_nonneg_right (sq_nonneg _))
      unfold L G
      rw [Real.norm_of_nonneg (by positivity),mul_add,mul_comm _ C]
      exact add_le_add (mul_le_mul_of_nonneg_left hf hC) (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
    have ih := (hi.const_mul C).add hg
    have il := ih.mono' hL.aestronglyMeasurable hu
    refine ⟨il,?_⟩
    rw [← integral_const_mul,← integral_add (hi.const_mul _) hg]
    exact integral_mono_ae il ih (hu.mono fun _ hx => (le_abs_self _).trans hx)
  have hc : total L ≤ C * total V + total G := by
    unfold total
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n hn => (hres n hn).2
  have hh : total H ≤ 8*J*total V := by
    unfold total
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn => (h n hn).2.2.2.2.2
  have h₀ : 0 < v₀ := by unfold v₀; positivity
  have he : v₀ * (2*(1+C+8*J)) = v := div_mul_cancel₀ _ (by positivity)
  have hx : C*v₀ ≤ v/2 := by linarith only [he,h₀,mul_nonneg hJ h₀.le]
  have hy : 8*J*v₀ ≤ v := by
    linarith only [he,h₀,mul_nonneg hC h₀.le,mul_nonneg hJ h₀.le]
  have hn : 0 ≤ η^2*m := mul_nonneg (sq_nonneg _) hm
  refine ⟨fun n h => (hres n h).1,?_,?_⟩
  · linarith only [hc,hG,mul_le_mul_of_nonneg_left hV hC,mul_le_mul_of_nonneg_right hx hn,
      mul_nonneg hv.le hB]
  linarith only [hh,mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 8*J),
    mul_le_mul_of_nonneg_right hy hn,mul_nonneg hv.le hB]

end RemovableSingularityLean.Weights
