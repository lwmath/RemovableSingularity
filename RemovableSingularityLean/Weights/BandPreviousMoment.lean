/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandShortening
import Mathlib.Tactic.Positivity

/-!
# The full preceding exponent on the new domain

§6. On every measurable part of the new domain
the preceding interpolated moment is exactly the full power,
so its integral there does not exceed the preceding bound.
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

theorem band_previous_moment (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η)
    (hsub : countDomain S M δ (i+1) ⊆ countInterior S M δ i ∩ countBand M (i+1))
    (hw : ∀ x ∈ countDomain S M δ i, 0 < W x)
    (hint : IntegrableOn (bandMomentDensity S W φ η M δ i) (countInterior S M δ i) radialMeasure)
    (hk : (∫ x in countInterior S M δ i, bandMomentDensity S W φ η M δ i x ∂radialMeasure) ≤ K)
    (hu : MeasurableSet U) (hU : U ⊆ countDomain S M δ (i+1)) :
    let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η))
    IntegrableOn g U radialMeasure ∧ (∫ x in U, g x ∂radialMeasure) ≤ K := by
  intro g
  have hh : U ⊆ countInterior S M δ i := hU.trans (hsub.trans inter_subset_left)
  have he : bandMomentDensity S W φ η M δ i =ᵐ[radialMeasure.restrict U] g :=
    (ae_restrict_mem hu).mono fun x hx => band_full_previous hc hmon hl hr hη (hU hx) W
  have hn : 0 ≤ᵐ[radialMeasure.restrict (countInterior S M δ i)] bandMomentDensity S W φ η M δ i := by
    filter_upwards [ae_restrict_mem (band_interior_measurable hs hp M δ i)] with x hx
    have hh' := hw x (band_interior_subset hs hp hx)
    exact mul_nonneg (mul_nonneg hh'.le (rpow_nonneg
      (div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) _)) (exp_pos _).le
  refine ⟨(hint.mono_set hh).congr he,?_⟩
  rw [← integral_congr_ae he]
  exact (setIntegral_mono_set hint hn (Eventually.of_forall fun _ h => hh h)).trans hk

end RemovableSingularityLean.Weights
