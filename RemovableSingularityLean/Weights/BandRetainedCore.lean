/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandShortening
public import RemovableSingularityLean.Weights.BandRetained
public import RemovableSingularityLean.Weights.BandInverseSquare
import Mathlib.Tactic.Positivity

/-!
# Retained mass on the next strict core

§6. The square of the new cutoff multiplies the preceding
moment. The other loss only involves the ends and the old rim.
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

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}
open RemovalCriteria
variable {α ρ : ℝ}
variable {z : E3}
variable {η : ℝ} {φ : ℝ → ℝ}
variable {K : ℝ}

theorem band_retained_core (hs : embedded_surface S) (hp : proper_in S P₀)
    (hsub : countDomain S M δ (i+1) ⊆ countInterior S M δ i ∩ countBand M (i+1))
    (hv : countInterior S M δ i ∩ countBand M (i+1) ⊆ countCore S M δ i)
    (hcut : ∀ x ∈ (countInterior S M δ i ∩ countBand M (i+1)) \ countCore S M δ (i+1),
      relativeCurvatureRadius S x ≤ bandCutoff (δ (i+1)*M))
    (hw : ∀ x ∈ countDomain S M δ i, 0 < W x)
    (hi : IntegrableOn W (countCore S M δ i) radialMeasure)
    (hone : (∫ x in countCore S M δ i, W x ∂radialMeasure) = 1)
    {e : ℝ} (he : (∫ x in countCore S M δ i \ (countInterior S M δ i ∩ countBand M (i+1)), W x ∂radialMeasure) ≤ e)
    (hint : IntegrableOn (fun x => W x * relativeCurvatureRadius S x ^ (-2 : ℝ))
      (countInterior S M δ i) radialMeasure)
    (hk : (∫ x in countInterior S M δ i, W x * relativeCurvatureRadius S x ^ (-2 : ℝ)
      ∂radialMeasure) ≤ K) :
    1 - e - bandCutoff (δ (i+1)*M)^2 * K ≤ ∫ x in countCore S M δ (i+1), W x ∂radialMeasure := by
  have hm := band_interior_measurable hs hp M δ i
  have hn : 0 ≤ᵐ[radialMeasure.restrict (countInterior S M δ i)]
      fun x => W x * relativeCurvatureRadius S x ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem hm] with x hx
    exact mul_nonneg (hw x (band_interior_subset hs hp hx)).le
      (rpow_nonneg (div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) _)
  have hc := count_core_subset S M δ
  refine band_retained (count_core_measurable hs hp _ _ _) (count_core_measurable hs hp _ _ _)
    (hm.inter (initial_band_measurable _ _)) ((hc _).trans hsub) hv
    (fun x hx => (hw x (hc i hx)).le) hi hone he hcut ?_ (hint.mono_set inter_subset_left)
    ((setIntegral_mono_set hint hn (Eventually.of_forall (show ∀ x ∈ countInterior S M δ i ∩ countBand M (i+1),
      x ∈ countInterior S M δ i from fun _ h => h.1))).trans hk)
  intro x hx
  have hr : 0 < ‖x‖ := hx.2.1
  exact div_pos (cappedRadius_pos hs (by positivity) hx.1.1.1) hr

end RemovableSingularityLean.Weights
