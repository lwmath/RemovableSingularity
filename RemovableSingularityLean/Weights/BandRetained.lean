/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialMeasure
public import RemovableSingularityLean.OneSidedCurvature.MassAnnulusRadius
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Retained mass from the previous count

§6. First remove the tails of the band. On the remaining region
the inverse square moment bounds the mass lost to the curvature cutoff.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OneSidedCurvature

theorem band_retained {R A V S : Set E3} {W : E3 → ℝ} {K E₀ l : ℝ}
    (hR : MeasurableSet R) (hA : MeasurableSet A) (hV : MeasurableSet V)
    (hsub : A ⊆ V) (hv : V ⊆ R) (hw : ∀ x ∈ R, 0 ≤ W x)
    (hi : IntegrableOn W R radialMeasure) (hone : (∫ x in R, W x ∂radialMeasure) = 1)
    (he : (∫ x in R \ V, W x ∂radialMeasure) ≤ E₀)
    (h₁ : ∀ x ∈ V \ A, relativeCurvatureRadius S x ≤ l)
    (hpos : ∀ x ∈ V, 0 < relativeCurvatureRadius S x)
    (hint : IntegrableOn (fun x => W x * relativeCurvatureRadius S x ^ (-2 : ℝ)) V radialMeasure)
    (hk : (∫ x in V, W x * relativeCurvatureRadius S x ^ (-2 : ℝ) ∂radialMeasure) ≤ K) :
    1 - E₀ - l ^ 2 * K ≤ ∫ x in A, W x ∂radialMeasure := by
  let g := fun x => W x * relativeCurvatureRadius S x ^ (-2 : ℝ)
  have hn : 0 ≤ᵐ[radialMeasure.restrict V] g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hv (ae_restrict_mem hR),
      ae_restrict_mem hV] with x hx hx'
    exact mul_nonneg (hw x hx) (rpow_nonneg (hpos x hx').le _)
  have hsmall : (∫ x in V \ A, W x ∂radialMeasure) ≤ l ^ 2 * K := by
    have hVA : V \ A ⊆ V := sdiff_subset
    refine (setIntegral_mono_on (hi.mono_set (hVA.trans hv))
      ((hint.mono_set hVA).const_mul (l ^ 2)) (hV.diff hA) ?_).trans ?_
    · intro x hx
      have hp := hpos x hx.1
      have heq : W x = relativeCurvatureRadius S x ^ 2 * g x := by
        dsimp only [g]
        rw [rpow_neg hp.le, rpow_two, mul_left_comm,
          mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'), mul_one]
      exact heq.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (h₁ x hx) 2)
        (mul_nonneg (hw x (hv hx.1)) (rpow_nonneg hp.le _)))
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hint hn
      (Eventually.of_forall fun _ h => hVA h)).trans hk) (sq_nonneg _)
  rw [setIntegral_sdiff hV hi hv, hone] at he
  rw [setIntegral_sdiff hA (hi.mono_set hv) hsub] at hsmall
  linarith only [he, hsmall]

end RemovableSingularityLean.Weights
