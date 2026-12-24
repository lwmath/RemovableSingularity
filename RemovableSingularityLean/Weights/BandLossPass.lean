/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAmplification
public import RemovableSingularityLean.Weights.BandLossNext
public import RemovableSingularityLean.Weights.BandEndFinite
public import RemovableSingularityLean.Weights.BandRimFinite
import Mathlib.Tactic.Linarith

/-!
# Passing the discarded mass bound to the next level

§6. Only the preceding interior moment is used.
The estimate on the new weight at both ends retains the fourth
inverse power and the transition estimate retains both moments.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory RemovalCriteria
open scoped RealInnerProductSpace ContDiff
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {W V : E3 → ℝ} {k φ : ℝ → ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {M η ε B C K D H τ J c α : ℝ}

theorem band_loss_pass (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ)
    (hf : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (hc' : c < (1/1000) * η / 8)
    (hsmall : 40 * δ 1 ≤ ε) (hc : 0 ≤ c) (hu : c ≤ 1)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hC : 0 ≤ C) (K : ℝ) (hD : 0 ≤ D)
    (hH : 2 ≤ H) (hτ : 0 < τ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ W₀ : E3 → ℝ, (∀ x ∈ S, 0 < W₀ x) →
      IntegrableOn (fun x => W₀ x * relativeCurvatureRadius S x ^ (-(2 + η₀)))
        (S ∩ initialBand M 0) radialMeasure →
      (∀ U : Set E3, MeasurableSet U → U ⊆ initialBand M 0 →
        (∀ x ∈ U, M / 4 ≤ |logRadius x - M|) →
        (∫ x in S ∩ U, W₀ x * relativeCurvatureRadius S x ^ (-(2 + η₀)) ∂radialMeasure) ≤
          C * exp (-ε*M/5)) →
      ∀ W V : E3 → ℝ, (∀ x ∈ countDomain S M δ i, 0 < W x) →
      IntegrableOn (bandMomentDensity S W φ η M δ i) (countInterior S M δ i) radialMeasure →
      (∫ x in countInterior S M δ i, bandMomentDensity S W φ η M δ i x ∂radialMeasure) ≤ K →
      (∀ x ∈ countDomain S M δ i, W x ≤
        D ^ i * exp (c * (∑ l ∈ Finset.range i, δ (l+1)) * M) * W₀ x) →
      bandRegular E3 S (countDomain S M δ (i+1)) V →
      IntegrableOn V (countCore S M δ (i+1)) radialMeasure →
      (∀ x ∈ countDomain S M δ (i+1), 0 < V x ∧ V x ≤ D * exp (c*(δ (i+1)*M)) * W x) →
      (∀ x ∈ countDomain S M δ (i+1), 0 ≤ V x ∧ V x ≤
        D ^ (i+1) * exp (c * (∑ l ∈ Finset.range (i+1), δ (l+1)) * M) * W₀ x) ∧
      (∫ x in countCore S M δ (i+1) \ (countInterior S M δ (i+1) ∩ countBand M (i+1+1)),
        V x ∂radialMeasure) ≤ τ + τ ∧
      (∀ U : Set E3, MeasurableSet U → U ⊆ countDomain S M δ (i+1) →
      (∀ x ∈ U, M / 4 ≤ |logRadius x - M|) →
      let f := fun x => V x * relativeCurvatureRadius S x ^ (-4 : ℝ)
      IntegrableOn f U radialMeasure ∧ (∫ x in U, f x ∂radialMeasure) < τ) ∧
      ∀ U : Set E3, MeasurableSet U → U ⊆ countDomain S M δ (i+1) →
      (∀ x ∈ U, relativeCurvatureRadius S x ≤ H * bandCutoff (δ (i+1)*M)) →
      let f := fun x => V x * relativeCurvatureRadius S x ^ (-2 : ℝ)
      let g := bandMomentDensity S V φ η M δ (i+1)
      IntegrableOn f U radialMeasure ∧ (∫ x in U, f x ∂radialMeasure) < τ ∧
        IntegrableOn g U radialMeasure ∧ (∫ x in U, g x ∂radialMeasure) < τ := by
  have ht : ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, 400 * ((i+1+1 : ℕ) : ℝ) ≤ M :=
    (Finset.eventually_all _).mpr (fun i _ => eventually_ge_atTop _)
  filter_upwards [ht,band_core_next hs hp h hd hstep N,
    band_end_finite hs hp hd hstep N hsmall hc hu hη₀ hC hD hτ,
    band_rim_finite hs hp h hd hstep N hf hmon hl hr hη hc' K hD
      (show 0 < H by linarith only [hH]) hτ] with M hm hsub hend hrim
  intro i hi W₀ hw₀ hinit htail W V hw hint hbound hprev hreg hiV hv
  have hV := band_regular_indicator hs hp hreg
  have hstep' (x) (hx : x ∈ countDomain S M δ (i+1)) := And.intro (hv x hx).1.le (hv x hx).2
  have hh := band_amplification (hsub i hi) hD hprev hstep'
  have he := hend i hi W₀ V hw₀ hinit htail hV hh
  have hr' := hrim i hi W V hw hint hbound hV hstep'
  refine ⟨hh,band_loss_next hs hp (hm i hi) (fun x hx => (hv x hx).1) hiV he ?_,he,hr'⟩
  intro U hu' hU hcut
  obtain ⟨hg,hg',_⟩ := hr' U hu' hU (fun x hx => (hcut x hx).trans
    (mul_le_mul_of_nonneg_right hH (exp_pos _).le))
  exact ⟨hg,hg'⟩

end RemovableSingularityLean.Weights
