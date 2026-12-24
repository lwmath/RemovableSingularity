/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandNormalize
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Keeping the previous weight on its whole defining domain

§6. The zero extension for the next count
uses the larger domain, even though normalization only integrates
over the core. No continuity of the pointwise normal is required.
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

theorem count_domain_measurable {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (M : ℝ) (δ : ℕ → ℝ) (i : ℕ) : MeasurableSet (countDomain S M δ i) := by
  have hS := measurableSet_gap_surface hs
  have he : countDomain S M δ i = countBand M i ∩
      ((↑) : S → E3) '' {z : S | i = 0 ∨ bandCutoff (δ i*M) / 10 < relativeCurvatureRadius S z} := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1.2,⟨z,hz.1.1⟩,hz.2,rfl⟩
    · rintro ⟨hz,w,hw,rfl⟩
      exact ⟨⟨w.property,hz⟩,hw⟩
  have hd : Measurable (fun z : S => relativeCurvatureRadius S z) :=
    (continuousOn_iff_continuous_domRestrict.mp (initial_radius_continuous hs hp)).measurable
  rw [he]
  refine (initial_band_measurable _ _).inter (hS.subtype_image ?_)
  by_cases hi : i = 0
  · simp [hi]
  simp only [hi,false_or]
  exact measurableSet_lt measurable_const hd

theorem band_step {R A : Set E3} {W Φ : E3 → ℝ} {c C L e : ℝ}
    (hm : MeasurableSet R) (ha : MeasurableSet A) (hsub : R ⊆ A)
    (hc : 0 ≤ c) (hC : 0 < C) (he : e < 1)
    (hw : ∀ x ∈ A, 0 < W x) (hW : Measurable W) (hi : IntegrableOn W R radialMeasure)
    (hret : 1 - e ≤ ∫ x in R, W x ∂radialMeasure)
    (hphi : Measurable (A.indicator Φ))
    (hb : ∀ x ∈ A, -log C ≤ Φ x ∧ Φ x ≤ L) :
    let Z := countNormalizer R W Φ c
    let V := countWeight R W Φ c
    0 < Z ∧ Z ≤ C ^ c / (1-e) ∧ Measurable (A.indicator V) ∧
    IntegrableOn V R radialMeasure ∧ (∫ x in R, V x ∂radialMeasure) = 1 ∧
    ∀ x ∈ A, 0 < V x ∧ V x ≤ C ^ c / (1-e) * exp (c*L) * W x := by
  intro Z V
  have hp : AEStronglyMeasurable Φ (radialMeasure.restrict R) := by
    refine hphi.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    exact indicator_of_mem (hsub hx) _
  obtain ⟨hz,hz',hh⟩ := band_normalize hm hsub hc hC he hw hi hret hp hb
  refine ⟨hz,hz',?_,hh⟩
  have heq : A.indicator V =
      A.indicator (fun x => Z * (W x * exp (c * A.indicator Φ x))) := by
    refine indicator_congr fun x hx => ?_
    rw [indicator_of_mem hx]
    rfl
  rw [heq]
  exact (measurable_const.mul (hW.mul (measurable_const.mul hphi).exp)).indicator ha

end RemovableSingularityLean.Weights
