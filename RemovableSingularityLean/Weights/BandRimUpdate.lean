/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPreviousMoment
public import RemovableSingularityLean.Weights.BandRimCost
public import RemovableSingularityLean.Weights.BandBroken
import Mathlib.Tactic.Positivity

/-!
# Both transition integrals from the preceding interior moment

§6. Use the same preceding full exponent to obtain
the inverse square estimate and the improved interpolated estimate
on any measurable part of the enlarged transition.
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

theorem band_rim_update (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η)
    (hsub : countDomain S M δ (i+1) ⊆ countInterior S M δ i ∩ countBand M (i+1))
    (hw : ∀ x ∈ countDomain S M δ i, 0 < W x)
    (hint : IntegrableOn (bandMomentDensity S W φ η M δ i) (countInterior S M δ i) radialMeasure)
    (hk : (∫ x in countInterior S M δ i, bandMomentDensity S W φ η M δ i x ∂radialMeasure) ≤ K)
    (hD : 0 ≤ D) (hH : 0 < H)
    (hV : Measurable ((countDomain S M δ (i+1)).indicator V))
    (hvw : ∀ x ∈ countDomain S M δ (i+1),
      0 ≤ V x ∧ V x ≤ D * exp (c*(δ (i+1)*M)) * W x)
    (hu : MeasurableSet U) (hU : U ⊆ countDomain S M δ (i+1))
    (hcut : ∀ x ∈ U, relativeCurvatureRadius S x ≤ H * bandCutoff (δ (i+1)*M)) :
    let d := relativeCurvatureRadius S
    let L := δ (i+1)*M
    let L' := δ (i+2)*M
    let f := fun x => V x * d x ^ (-2 : ℝ)
    let g := bandMomentDensity S V φ η M δ (i+1)
    IntegrableOn f U radialMeasure ∧
      (∫ x in U, f x ∂radialMeasure) ≤ D * H ^ η * (exp (c*L) * bandCutoff L ^ η) * K ∧
    IntegrableOn g U radialMeasure ∧
      (∫ x in U, g x ∂radialMeasure) ≤ D * (exp 16 * (1000*H) ^ (η/2)) *
        (exp (c*L) * (bandCutoff L / bandCutoff L') ^ (η/2)) * K := by
  intro d L L' f g
  let A := countDomain S M δ (i+1)
  have ha : A ⊆ S := fun _ hx => hx.1.1
  obtain ⟨hg,hg'⟩ := band_previous_moment hs hp hc hmon hl hr hη hsub hw hint hk hu hU
  have hpos (x) (hx : x ∈ U) : 0 ≤ W x :=
    (hw _ (band_interior_subset hs hp (hsub (hU hx)).1)).le
  have hdp (x) (hx : x ∈ U) : 0 < d x := by
    have h₀ : 0 < ‖x‖ := (hU hx).1.2.1
    exact div_pos (cappedRadius_pos hs (by positivity) (ha (hU hx))) h₀
  have hd : AEMeasurable d (radialMeasure.restrict U) :=
    ((initial_radius_continuous hs hp).mono (hU.trans ha)).aemeasurable hu
  obtain ⟨hf,hf'⟩ := band_rim_cost hs hp hD hH hη ha hu hU hV
    (c := c) (L := L) (W := W)
    (fun x hx => ⟨(hvw x (hU hx)).1,(hvw x (hU hx)).2,hpos x hx,hcut x hx⟩) hg
  obtain ⟨hi,hi'⟩ := band_broken hc hmon hl hr hs hp hD hH zero_lt_one hη ha hu hU hV hd
    (c := c) (L := L) (L' := L') (W := W) (fun x hx =>
      ⟨(hvw x (hU hx)).1,(hvw x (hU hx)).2,hpos x hx,hdp x hx,hcut x hx,by rw [one_mul]⟩) hg
  have hL : 0 < bandCutoff L := exp_pos _
  have hL' : 0 < bandCutoff L' := exp_pos _
  rw [Real.one_rpow,one_mul] at hi'
  exact ⟨hf,hf'.trans (mul_le_mul_of_nonneg_left hg' (by positivity)),hi,
    hi'.trans (mul_le_mul_of_nonneg_left hg' (by positivity))⟩

end RemovableSingularityLean.Weights
