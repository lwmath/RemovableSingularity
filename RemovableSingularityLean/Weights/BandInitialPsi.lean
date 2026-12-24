/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDensity
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The interpolated inverse moment at the initial count

§6. The upper power bound for the interpolation factor
and the order of the exponents give a majorant on the initial band.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Metric MeasureTheory OneSidedCurvature LocalGeometry
open scoped ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_initial_psi {S : Set E3} {δ : ℕ → ℝ} {M η₀ η K : ℝ} {W : E3 → ℝ} {φ : ℝ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContDiff ℝ ∞ φ)
    (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    (hη : 0 < η) (hη' : η ≤ η₀) (hL : 0 ≤ δ 1 * M) (hw : ∀ x ∈ S, 0 < W x)
    (hm : Measurable W)
    (hi : IntegrableOn (fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η₀)))
      (S ∩ initialBand M 0) radialMeasure)
    (hk : (∫ x in S ∩ initialBand M 0, W x * relativeCurvatureRadius S x ^ (-(2 + η₀))
      ∂radialMeasure) ≤ K) :
    IntegrableOn (bandMomentDensity S W φ η M δ 0) (countInterior S M δ 0) radialMeasure ∧
      (∫ x in countInterior S M δ 0, bandMomentDensity S W φ η M δ 0 x ∂radialMeasure) ≤ K := by
  let V := countInterior S M δ 0
  let t := bandCutoff (δ 1 * M) / 1000
  let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η₀))
  let f := bandMomentDensity S W φ η M δ 0
  have ht : 0 < t := div_pos (exp_pos _) (by norm_num)
  have ht' : t ≤ 1 := by
    have hu : bandCutoff (δ 1 * M) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hL)
    unfold t
    linarith only [hu]
  have hv : MeasurableSet V := band_interior_measurable hs hp M δ 0
  have hsub : V ⊆ S ∩ initialBand M 0 := fun _ hx =>
    ⟨hx.1.1, count_band_subset M 0 (band_interior_subset hs hp hx).1.2⟩
  have hd (x) (hx : x ∈ V) : 0 < relativeCurvatureRadius S x := by
    have hn : 0 < ‖x‖ := hx.1.2.1
    exact div_pos (cappedRadius_pos hs (by positivity) hx.1.1) hn
  have hb (x) (hx : x ∈ V) : 0 ≤ f x ∧ f x ≤ g x := by
    have hn : 0 < ‖x‖ := hx.1.2.1
    have hd' : relativeCurvatureRadius S x ≤ 1 := (div_le_iff₀ hn).mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [hn]))
    have hψ := band_psi_bounds hc hmon hl hr hη ht (hd x hx) hd' ht'
    have hw' := (hw x hx.1.1).le
    have hnn := mul_nonneg hw' (rpow_nonneg (hd x hx).le (-2))
    refine ⟨mul_nonneg hnn (exp_pos _).le, (mul_le_mul_of_nonneg_left hψ.2 hnn).trans ?_⟩
    rw [mul_assoc, ← rpow_add (hd x hx)]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge (hd x hx) hd' (by linarith only [hη'])) hw'
  have hdc : ContinuousOn (relativeCurvatureRadius S) V :=
    (initial_radius_continuous hs hp).mono (fun _ hx => hx.1.1)
  have hψc : ContinuousOn (fun x => bandPsi φ η t (relativeCurvatureRadius S x)) V :=
    (band_psi_smooth hc η t).continuousOn.comp hdc hd
  have hf : IntegrableOn f V radialMeasure := by
    refine (hi.mono_set hsub).mono' ((hm.aemeasurable.mul
      ((hdc.aemeasurable hv).pow_const (-2 : ℝ))).mul (hψc.aemeasurable hv)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hv] with x hx
    rw [Real.norm_of_nonneg (hb x hx).1]
    exact (hb x hx).2
  have hgn : 0 ≤ᵐ[radialMeasure.restrict (S ∩ initialBand M 0)] g := by
    filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).inter
      (initial_band_measurable M 0))] with x hx
    exact mul_nonneg (hw x hx.1).le (rpow_nonneg
      (div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) _)
  refine ⟨hf, (setIntegral_mono_on hf (hi.mono_set hsub) hv (fun x hx => (hb x hx).2)).trans ?_⟩
  exact (setIntegral_mono_set hi hgn (Eventually.of_forall fun _ h => hsub h)).trans hk

end RemovableSingularityLean.Weights
