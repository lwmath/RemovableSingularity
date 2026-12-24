/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module


public import RemovableSingularityLean.Weights.BandCoreNext
public import RemovableSingularityLean.Weights.BandStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dropping inverse powers on the current core

§6. Restrict a regular weight to its defining domain.
The core losses are controlled by the weighted costs on each part.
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

theorem band_regular_indicator (hs : embedded_surface S) (hp : proper_in S P₀)
    (hreg : bandRegular E3 S (countDomain S M δ i) W) :
    Measurable ((countDomain S M δ i).indicator W) := by
  let A := countDomain S M δ i
  have hw : ContinuousOn W A := fun _ hx =>
    (band_regular_within hs hx.1.1 hx.1.2.1 hreg hx).continuousWithinAt.mono (fun _ hz => hz.1.1)
  apply measurable_of_restrict_of_restrict_compl (count_domain_measurable hs hp M δ i)
  · have he : A.domRestrict (A.indicator W) = A.domRestrict W :=
      funext fun x => indicator_of_mem x.property _
    rw [he]
    exact (continuousOn_iff_continuous_domRestrict.mp hw).measurable
  have he : Aᶜ.domRestrict (A.indicator W) = fun _ => 0 :=
    funext fun x => indicator_of_notMem x.property _
  rw [he]
  exact measurable_const

theorem band_core_cost (hs : embedded_surface S) {r : ℝ} (hr : r ≤ 0)
    (hw : ∀ x ∈ countDomain S M δ i, 0 < W x)
    (hi : IntegrableOn W (countCore S M δ i) radialMeasure)
    (hu : MeasurableSet U) (hU : U ⊆ countCore S M δ i)
    (hg : IntegrableOn (fun x => W x * relativeCurvatureRadius S x ^ r) U radialMeasure) :
    (∫ x in U, W x ∂radialMeasure) ≤
      ∫ x in U, W x * relativeCurvatureRadius S x ^ r ∂radialMeasure := by
  apply setIntegral_mono_on (hi.mono_set hU) hg hu
  intro x hx
  have hn : 0 < ‖x‖ := (hU hx).1.2.1
  have hd : 0 < relativeCurvatureRadius S x :=
    div_pos (cappedRadius_pos hs (by positivity) (hU hx).1.1) hn
  have hd' : relativeCurvatureRadius S x ≤ 1 := (div_le_iff₀ hn).mpr
    ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [hn]))
  exact le_mul_of_one_le_right (hw _ (count_core_subset _ _ _ _ (hU hx))).le
    (one_le_rpow_of_pos_of_le_one_of_nonpos hd hd' hr)


end RemovableSingularityLean.Weights
