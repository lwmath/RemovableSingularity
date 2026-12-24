/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRimUpdate
public import RemovableSingularityLean.Weights.BandRimLimits

/-!
# Uniform smallness on enlarged transitions at every level

§6. For fixed bounds on the normalization and the
preceding moment, both transition estimates hold simultaneously
on any finite sequence of counts, for arbitrary measurable subsets.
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

theorem band_rim_finite (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ)
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η)
    (hc' : c < (1/1000) * η / 8) (K : ℝ) (hD : 0 ≤ D) (hH : 0 < H) (hτ : 0 < τ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ W V : E3 → ℝ, (∀ x ∈ countDomain S M δ i, 0 < W x) →
      IntegrableOn (bandMomentDensity S W φ η M δ i) (countInterior S M δ i) radialMeasure →
      (∫ x in countInterior S M δ i, bandMomentDensity S W φ η M δ i x ∂radialMeasure) ≤ K →
      Measurable ((countDomain S M δ (i+1)).indicator V) →
      (∀ x ∈ countDomain S M δ (i+1), 0 ≤ V x ∧ V x ≤ D * exp (c*(δ (i+1)*M)) * W x) →
      ∀ U : Set E3, MeasurableSet U → U ⊆ countDomain S M δ (i+1) →
      (∀ x ∈ U, relativeCurvatureRadius S x ≤ H * bandCutoff (δ (i+1)*M)) →
      let f := fun x => V x * relativeCurvatureRadius S x ^ (-2 : ℝ)
      let g := bandMomentDensity S V φ η M δ (i+1)
      IntegrableOn f U radialMeasure ∧ (∫ x in U, f x ∂radialMeasure) < τ ∧
        IntegrableOn g U radialMeasure ∧ (∫ x in U, g x ∂radialMeasure) < τ := by
  refine (Finset.eventually_all _).mpr ?_
  intro i hi
  have ha := ((band_rim_limit (hd (i+1)) hη hc').const_mul (D * H ^ η)).mul_const K
  have hb := ((band_broken_limit (hd (i+1)) hη hc' (hstep (i+1) (by omega))).const_mul
    (D * (exp 16 * (1000*H) ^ (η/2)))).mul_const K
  simp only [mul_zero,zero_mul] at ha hb
  filter_upwards [band_shortening hs hp h hd hstep N,ha.eventually (gt_mem_nhds hτ),
    hb.eventually (gt_mem_nhds hτ)] with M hshort h₁ h₂
  intro W V hw hint hk hV hvw U hu hU hcut f g
  obtain ⟨hi,ha',hi',hb'⟩ := band_rim_update hs hp hc hmon hl hr hη (hshort i hi).1
    hw hint hk hD hH hV hvw hu hU hcut
  exact ⟨hi,ha'.trans_lt h₁,hi',hb'.trans_lt h₂⟩

end RemovableSingularityLean.Weights
