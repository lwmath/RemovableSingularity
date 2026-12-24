/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBaseComparison
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Segment mass from the initial inverse moment

§6 at step one. The bound is uniform in the line,
the initial smoothing and all scale parameters. Use the ordinary
integral of the initial inverse moment on the original band.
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

theorem band_base_sum :
    ∃ B : ℝ, 0 < B ∧ ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ →
    bandNeighbors S → ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) →
    ∀ᶠ M : ℝ in atTop, ∀ {α ε η K : ℝ},
      α ∈ Icc (0:ℝ) 1 → ε ∈ Icc (0:ℝ) 1 → 0 < η → 0 ≤ K →
      let W := initialWeight S α ε M
      let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η))
      0 < initialMass S α ε M → IntegrableOn g (S ∩ initialBand M 0) radialMeasure →
      (∫ x in S ∩ initialBand M 0, g x ∂radialMeasure) ≤ K →
      ∀ x ∈ countDomain S M δ 1,
      ∀ n : E3, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      let T := bandLength (δ 1*M)
      (∑ t ∈ bandSupport S x n T, bandMass W x n t) ≤ B * K := by
  obtain ⟨B,hB,h⟩ := band_disk_sum
  refine ⟨B * exp 3,by positivity,?_⟩
  intro S hs hp hn δ hd hstep
  filter_upwards [h hs hp hn hd hstep 1] with M hm
  intro α ε η K ha he hη hK W g hmass hint hbound
  have hw (z : E3) : 0 ≤ W z :=
    mul_nonneg (mul_nonneg (inv_pos.mpr hmass).le (rpow_nonneg (norm_nonneg _) _)) (exp_pos _).le
  refine hm 0 (by simp) W (exp 3) K (exp_pos _) hK (fun y _ => hw y)
    (fun _ hy _ hz => band_base_comparison hp ha he hmass hy.1.1 hz.1.1) ?_
  have hsub : countInterior S M δ 0 ⊆ S ∩ initialBand M 0 := by
    rintro z ⟨⟨hz,hr,hl,hu⟩,_⟩
    rw [Nat.cast_zero] at hl hu
    exact ⟨hz,hr,by linarith only [hl],by linarith only [hu]⟩
  have hnn : ∀ᵐ z ∂radialMeasure.restrict (S ∩ initialBand M 0), 0 ≤ g z :=
    Eventually.of_forall fun z => mul_nonneg (hw z) (rpow_nonneg
      (div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) _)
  have he' := ENNReal.ofReal_le_ofReal hbound
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn] at he'
  refine (lintegral_mono_set hsub).trans ((lintegral_mono_ae ?_).trans he')
  filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).inter
    (initial_band_measurable M 0))] with z hz
  have hnz := norm_pos_iff.mpr (hp.1 hz.1).2
  have hpos : 0 < relativeCurvatureRadius S z :=
    div_pos (cappedRadius_pos hs (by positivity) hz.1) hnz
  have hle : relativeCurvatureRadius S z ≤ 1 := (div_le_iff₀ hnz).mpr
    ((cappedRadius_le_cap (by positivity : 0 ≤ ‖z‖ / 100) S z).trans (by linarith only [hnz]))
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hpos hle (by linarith only [hη] : -(2+η) ≤ -2)) (hw z))

end RemovableSingularityLean.Weights
