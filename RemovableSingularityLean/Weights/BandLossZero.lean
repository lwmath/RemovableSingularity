/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module


public import RemovableSingularityLean.Weights.BandCoreCosts
public import RemovableSingularityLean.Weights.BandLostMass
import Mathlib.Tactic.Linarith

/-!
# Mass discarded at the initial level

§6. At level zero there is no transition region.
The original end estimate only needs its initial moment.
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
variable {D H τ : ℝ} {V : E3 → ℝ}

theorem band_loss_zero (hs : embedded_surface S) (hp : proper_in S P₀)
    {η₀ : ℝ} (hM : 400 ≤ M) (hτ : 0 ≤ τ) (he : C * exp (-ε*M/5) ≤ τ)
    (hη₀ : 0 < η₀) (hw : ∀ x ∈ S, 0 < W x)
    (hi : IntegrableOn W (countCore S M δ 0) radialMeasure)
    (hg : IntegrableOn (fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η₀)))
      (S ∩ initialBand M 0) radialMeasure)
    (htail : ∀ U : Set E3, MeasurableSet U → U ⊆ initialBand M 0 →
        (∀ x ∈ U, M / 4 ≤ |logRadius x - M|) →
        (∫ x in S ∩ U, W x * relativeCurvatureRadius S x ^ (-(2 + η₀)) ∂radialMeasure) ≤
          C * exp (-ε*M/5)) :
    (∫ x in countCore S M δ 0 \ (countInterior S M δ 0 ∩ countBand M (0+1)),
      W x ∂radialMeasure) ≤ τ + τ := by
  apply band_lost_mass (by simpa using hM) (fun x hx => (hw _ hx.1.1).le) hi
  · let U := {x ∈ countCore S M δ 0 | M/4 ≤ |logRadius x - M|}
    have hl : Measurable logRadius := measurable_norm.log.neg
    have hu : MeasurableSet U := (count_core_measurable hs hp M δ 0).inter
      (measurableSet_le measurable_const (continuous_abs.measurable.comp (hl.sub_const M)))
    have hU : U ⊆ countCore S M δ 0 := fun _ hx => hx.1
    have huu := hU
    rw [count_core_zero] at huu
    have hh := htail U hu (huu.trans inter_subset_right) (fun _ hx => hx.2)
    rw [inter_eq_right.mpr (huu.trans inter_subset_left)] at hh
    exact (band_core_cost hs (by linarith only [hη₀] : -(2+η₀) ≤ 0)
      (fun x hx => hw _ hx.1.1) hi hu hU (hg.mono_set huu)).trans (hh.trans he)
  simpa using hτ


end RemovableSingularityLean.Weights
