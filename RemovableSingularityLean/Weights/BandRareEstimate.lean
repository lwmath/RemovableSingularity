/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bound on the exceptional part of both later measures
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

open scoped ENNReal
local notation "E" => ENNReal.ofReal
variable {α ε c J D H η τ : ℝ} {k φ : ℝ → ℝ} {j : ℕ}

theorem band_rare_estimate (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ {i j : ℕ}, i < j → j ≤ N →
      ∀ {α ε J c η C H τ B : ℝ} {k φ : ℝ → ℝ}, 0 ≤ c → η ≤ 1 →
      0 ≤ C ^ c / (1 - 3*τ) → 0 ≤ B →
      let θ := bandExponent α c i
      let U := bandIterate S α ε M δ k J c
      let L := δ (i+1)*M
      let T := bandLength L
      |θ| ≤ 1 → (∀ y ∈ countDomain S M δ i, 0 < U i y) →
      bandRegular E3 S (countDomain S M δ i) (U i) →
      (∀ y ∈ countDomain S M δ i, relativeCurvatureRadius S y * ‖bandZ S (U i) θ y‖ ≤ B) →
      (∀ l < j, bandStepCosts S M δ l (initialWeight S α ε M) (U l) k α J c φ η C H τ) →
      ∀ A : Set E3, MeasurableSet A → A ⊆ S ∩ countBand M j →
      (∀ x ∈ A, bandCutoff (δ j*M) ≤ relativeCurvatureRadius S x) →
      ∀ P : E3 → ℝ, (∀ x ∈ A, P x ≤ relativeCurvatureRadius S x ^ (-η)) →
      (∫⁻ x in A ∩ bandExceptional S (U i) θ L J,
        E (U j x * relativeCurvatureRadius S x ^ (-2 : ℝ) * P x) ∂radialMeasure) ≤
      E ((C ^ c / (1 - 3*τ))^(j-i) * (exp (2*c*L) * exp ((3/1000)*L) *
        (K * exp ((B+1)/4096) * M / T * exp (-L + 2*J + θ*(1/20)*L)))) := by
  obtain ⟨K,hK,hw⟩ := band_rare_weight hs hp h
  refine ⟨K,hK,?_⟩
  intro δ hd hstep N
  filter_upwards [hw hd hstep N,band_domains hs hp h hd hstep N,eventually_ge_atTop (0:ℝ)]
    with M hm hdomains hM
  intro i j hij hj α ε J c η C H τ B k φ hc hη hD hB θ U L T hθ hpos hreg hZ
    hcost A hA hsub hcut P hP
  have hi := Finset.mem_range.mpr (hij.trans_le hj)
  have he (x) (hx : x ∈ A) := band_rare_nesting hd hstep hM hij (hsub hx) (hcut x hx)
  have hmass := hm i hi (J := J) hpos hreg hθ hB hZ A
    (fun _ hx => (he _ hx).1) (fun _ hx => (he _ hx).2.1)
  refine band_rare_transfer hA hη (pow_nonneg hD _) hmass ?_
  intro x hx d
  have h₀ : 0 < ‖x‖ := (hsub hx).2.1
  have hd' : d ≤ 1 := (div_le_one h₀).mpr
    ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans (by linarith only [h₀]))
  obtain ⟨hz,_,hh⟩ := hdomains i hi x (he x hx).2.2 _ (Or.inl rfl)
  have hu : 0 ≤ U i x := (hpos x (by simpa [bandPoint] using (hh 0 hz).1)).le
  obtain ⟨hv,hv'⟩ := band_rare_update hd hstep hM hc hD hij (hsub hx) (hcut x hx) hu hcost
  exact ⟨(he x hx).2.1,hd',hu,hv,hv',hP x hx⟩


end RemovableSingularityLean.Weights
