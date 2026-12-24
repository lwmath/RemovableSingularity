/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDomain
public import RemovableSingularityLean.Weights.InitialRadius
public import RemovableSingularityLean.Weights.InitialMeasure
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith

/-!
# The region used to normalize each weight

§6. The defining and normalizing domains use
different strict thresholds. The original band has no cutoff.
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

@[expose] noncomputable def countCore (S : Set E3) (M : ℝ) (δ : ℕ → ℝ)
    (i : ℕ) : Set E3 :=
  {z ∈ S ∩ countBand M i | i = 0 ∨ bandCutoff (δ i*M) < relativeCurvatureRadius S z}

theorem count_core_zero (S : Set E3) (M : ℝ) (δ : ℕ → ℝ) :
    countCore S M δ 0 = S ∩ initialBand M 0 := by
  ext x
  simp [countCore,countBand]

theorem count_core_subset (S : Set E3) (M : ℝ) (δ : ℕ → ℝ) (i : ℕ) :
    countCore S M δ i ⊆ countDomain S M δ i := by
  rintro x ⟨hx,hx'⟩
  have h : 0 < bandCutoff (δ i*M) := exp_pos _
  exact ⟨hx,hx'.imp_right fun hh => by linarith only [h,hh]⟩

theorem count_core_measurable {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (M : ℝ) (δ : ℕ → ℝ) (i : ℕ) : MeasurableSet (countCore S M δ i) := by
  have hS := measurableSet_gap_surface hs
  by_cases hi : i = 0
  · rw [hi,count_core_zero]
    exact hS.inter (initial_band_measurable _ _)
  have he : countCore S M δ i = countBand M i ∩
      ((↑) : S → E3) '' {z : S | bandCutoff (δ i*M) < relativeCurvatureRadius S z} := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1.2,⟨z,hz.1.1⟩,hz.2.resolve_left hi,rfl⟩
    · rintro ⟨hz,w,hw,rfl⟩
      exact ⟨⟨w.property,hz⟩,Or.inr hw⟩
  have hd : Measurable (fun z : S => relativeCurvatureRadius S z) :=
    (continuousOn_iff_continuous_domRestrict.mp (initial_radius_continuous hs hp)).measurable
  rw [he]
  exact (initial_band_measurable _ _).inter
    (hS.subtype_image (measurableSet_lt measurable_const hd))

end RemovableSingularityLean.Weights
