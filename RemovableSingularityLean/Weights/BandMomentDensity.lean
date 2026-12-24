/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandInteriorBall
public import RemovableSingularityLean.Weights.BandCore
public import RemovableSingularityLean.Weights.BandPsiBounds
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The inverse moment on the interior of a count

§6. Use the actual next threshold in the interpolated
power. Its factor is at least one, so this moment controls the
inverse square cost of the disjoint disks.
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

@[expose] noncomputable def bandMomentDensity (S : Set E3) (W : E3 → ℝ)
    (φ : ℝ → ℝ) (η M : ℝ) (δ : ℕ → ℝ) (i : ℕ) (x : E3) : ℝ :=
  let d := relativeCurvatureRadius S x
  W x * d ^ (-2 : ℝ) * bandPsi φ η (bandCutoff (δ (i+1)*M)/1000) d

theorem band_interior_measurable (hs : embedded_surface S) (hp : proper_in S P₀)
    (M : ℝ) (δ : ℕ → ℝ) (i : ℕ) : MeasurableSet (countInterior S M δ i) := by
  let A := initialBand M (-(100*i) - 98)
  have he : countInterior S M δ i = A ∩ ((↑) : S → E3) ''
      {z : S | i = 0 ∨ 2 * bandCutoff (δ i*M) < relativeCurvatureRadius S z} := by
    ext z
    exact ⟨fun hz => ⟨hz.1.2,⟨z,hz.1.1⟩,hz.2,rfl⟩,by rintro ⟨hz,w,hw,rfl⟩;exact ⟨⟨w.property,hz⟩,hw⟩⟩
  have hd : Measurable (fun z : S => relativeCurvatureRadius S z) :=
    (continuousOn_iff_continuous_domRestrict.mp (initial_radius_continuous hs hp)).measurable
  rw [he]
  refine (initial_band_measurable _ _).inter ((measurableSet_gap_surface hs).subtype_image ?_)
  by_cases hi : i = 0
  · simp [hi]
  simp only [hi,false_or]
  exact measurableSet_lt measurable_const hd

theorem band_interior_subset (hs : embedded_surface S) (hp : proper_in S P₀) :
    countInterior S M δ i ⊆ countDomain S M δ i := by
  intro x hx
  have hr : 0 < ‖x‖ := hx.1.2.1
  have hs' := cappedRadius_pos hs (by positivity : 0 < ‖x‖/100) hx.1.1
  exact (band_interior_ball hs hp hx hx.1.1 (by
    rw [intrinsicEDist_self hx.1.1]
    exact ENNReal.ofReal_pos.mpr (by positivity))).1

end RemovableSingularityLean.Weights
