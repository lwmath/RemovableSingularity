/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBaseError
public import RemovableSingularityLean.Weights.BandCore
import Mathlib.Tactic.Linarith

/-!
# Positive radial measure of every normalizing core

§6. Use the original density
on every core. This only proves nonvanishing, independent
of a comparison between successive updated weights.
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

open InnerProductSpace MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}
open RemovalCriteria
variable {α ρ : ℝ}

theorem band_core_volume (hs : embedded_surface S) (hp : proper_in S P₀)
    {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i) (N : ℕ)
    {η : ℝ} (hη : 0 < η) (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ W : E3 → ℝ,
      let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η))
      (∀ x ∈ S, 0 ≤ W x) →
      IntegrableOn W (S ∩ initialBand M 0) radialMeasure →
      (∫ x in S ∩ initialBand M 0, W x ∂radialMeasure) = 1 →
      IntegrableOn g (S ∩ initialBand M 0) radialMeasure →
      (∫ x in S ∩ initialBand M 0, g x ∂radialMeasure) ≤ K →
      (∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M 0 →
        (∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
        (∫ x in S ∩ A, g x ∂radialMeasure) ≤ K * exp (-ε * M / 5)) →
      ∀ i ∈ Finset.range N, radialMeasure (countCore S M δ (i+1)) ≠ 0 := by
  have hh : ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      400 * ((i+1 : ℕ) : ℝ) ≤ M ∧ bandBaseError K ε (δ (i+1)) M < 1 :=
    (Finset.eventually_all _).mpr fun i _ =>
      (eventually_ge_atTop _).and ((band_base_error hε (hd (i+1)) K).1.eventually
        (gt_mem_nhds zero_lt_one))
  filter_upwards [hh] with M hm
  intro W g hw hi hone hg hk ht i hI
  obtain ⟨hM,he⟩ := hm i hI
  have hh' := band_base_loss_at (i := i+1) hs hp hM hη hw hi hone δ hg hk ht
  intro hz
  rw [Measure.restrict_eq_zero.mpr hz,integral_zero_measure] at hh'
  unfold bandBaseError at he
  linarith only [hh',he]

end RemovableSingularityLean.Weights
