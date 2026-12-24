/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCore
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.TautoSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Retained mass at a prescribed count

§6. At both ends use the tail estimate for the initial
moment. On the shortened band the discarded mass is controlled by
the square of the cutoff at that count times that same moment.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

theorem band_base_loss_at {S : Set E3} {M η ε K : ℝ} {W : E3 → ℝ} {i : ℕ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hM : 400 * (i : ℝ) ≤ M) (hη : 0 < η)
    (hw : ∀ x ∈ S, 0 ≤ W x)
    (hi : IntegrableOn W (S ∩ initialBand M 0) radialMeasure)
    (hone : (∫ x in S ∩ initialBand M 0, W x ∂radialMeasure) = 1)
    (δ : ℕ → ℝ) :
    let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η))
    IntegrableOn g (S ∩ initialBand M 0) radialMeasure →
    (∫ x in S ∩ initialBand M 0, g x ∂radialMeasure) ≤ K →
    (∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M 0 →
      (∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
      (∫ x in S ∩ A, g x ∂radialMeasure) ≤ K * exp (-ε * M / 5)) →
    1 - K * exp (-ε * M / 5) - bandCutoff (δ i*M)^2 * K ≤
      ∫ x in countCore S M δ i, W x ∂radialMeasure := by
  intro g hg hk ht
  let A := S ∩ initialBand M 0
  let B := S ∩ countBand M i
  let R := countCore S M δ i
  let l := bandCutoff (δ i*M)
  have hB : B ⊆ A := inter_subset_inter_right _ (count_band_subset _ _)
  have hR : R ⊆ B := fun _ h => h.1
  have hmA : MeasurableSet A := (measurableSet_gap_surface hs).inter (initial_band_measurable _ _)
  have hmB : MeasurableSet B := (measurableSet_gap_surface hs).inter (initial_band_measurable _ _)
  have hmR : MeasurableSet R := count_core_measurable hs hp _ _ _
  have hb (x) (hx : x ∈ S) : W x ≤ g x ∧ W x ≤ relativeCurvatureRadius S x ^ 2 * g x := by
    have hn := norm_pos_iff.mpr (hp.1 hx).2
    have hd : 0 < relativeCurvatureRadius S x := div_pos (cappedRadius_pos hs (by positivity) hx) hn
    have hd' : relativeCurvatureRadius S x ≤ 1 := (div_le_iff₀ hn).mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [hn]))
    have hh := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hd hd'
      (by linarith only [hη] : -(2+η) ≤ -2)) (hw x hx)
    rw [rpow_neg hd.le,rpow_two,← div_eq_mul_inv,div_le_iff₀' (by positivity)] at hh
    have hnn : 0 ≤ g x := mul_nonneg (hw x hx) (rpow_nonneg hd.le _)
    exact ⟨hh.trans (mul_le_of_le_one_left hnn (pow_le_one₀ hd.le hd')),hh⟩
  have htail : (∫ x in A \ B, W x ∂radialMeasure) ≤ K * exp (-ε*M/5) := by
    refine (setIntegral_mono_on (hi.mono_set sdiff_subset) (hg.mono_set sdiff_subset)
      (hmA.diff hmB) (fun x hx => (hb x hx.1.1).1)).trans ?_
    have he : A \ B = S ∩ (initialBand M 0 \ countBand M i) := by unfold A B; tauto_set
    rw [he]
    refine ht _ ((initial_band_measurable _ _).diff (initial_band_measurable _ _)) sdiff_subset ?_
    intro x hx
    by_contra! h
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    apply hx.2
    refine ⟨hx.1.1,?_⟩
    exact ⟨by linarith only [hM,hl],by linarith only [hM,hu]⟩
  have hsmall : (∫ x in B \ R, W x ∂radialMeasure) ≤ l^2 * K := by
    have hsub : B \ R ⊆ A := sdiff_subset.trans hB
    have hgn : 0 ≤ᵐ[radialMeasure.restrict A] g := by
      filter_upwards [ae_restrict_mem hmA] with x hx
      exact (hw x hx.1).trans (hb x hx.1).1
    refine (setIntegral_mono_on (hi.mono_set hsub) ((hg.mono_set hsub).const_mul (l^2))
      (hmB.diff hmR) ?_).trans ?_
    · intro x hx
      have hl : relativeCurvatureRadius S x ≤ l := le_of_not_gt fun h => hx.2 ⟨hx.1,Or.inr h⟩
      have hd : 0 ≤ relativeCurvatureRadius S x := div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
      obtain ⟨h₁,h₂⟩ := hb x hx.1.1
      exact h₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hl _) ((hw x hx.1.1).trans h₁))
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hg hgn
      (Eventually.of_forall fun _ h => hsub h)).trans hk) (sq_nonneg _)
  rw [setIntegral_sdiff hmB hi hB,hone] at htail
  rw [setIntegral_sdiff hmR (hi.mono_set hB) hR] at hsmall
  linarith only [htail,hsmall]

theorem band_base_loss {S : Set E3} {M η ε K : ℝ} {W : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hM : 400 ≤ M) (hη : 0 < η)
    (hw : ∀ x ∈ S, 0 ≤ W x)
    (hi : IntegrableOn W (S ∩ initialBand M 0) radialMeasure)
    (hone : (∫ x in S ∩ initialBand M 0, W x ∂radialMeasure) = 1)
    (δ : ℕ → ℝ) :
    let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η))
    IntegrableOn g (S ∩ initialBand M 0) radialMeasure →
    (∫ x in S ∩ initialBand M 0, g x ∂radialMeasure) ≤ K →
    (∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M 0 →
      (∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
      (∫ x in S ∩ A, g x ∂radialMeasure) ≤ K * exp (-ε * M / 5)) →
    1 - K * exp (-ε * M / 5) - bandCutoff (δ 1*M)^2 * K ≤
      ∫ x in countCore S M δ 1, W x ∂radialMeasure :=
  band_base_loss_at (i := 1) hs hp (by simpa only [Nat.cast_one, mul_one] using hM) hη hw hi hone δ

end RemovableSingularityLean.Weights
