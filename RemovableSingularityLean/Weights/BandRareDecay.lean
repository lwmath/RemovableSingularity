/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing of the exceptional part before the current moment bound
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

theorem band_rare_decay (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) (hd : ∀ l, 0 < δ l)
    (hstep : ∀ l : ℕ, 1 ≤ l → δ (l+1) / δ l ≤ 1 / 4) (hij : i < j)
    (ha : α ∈ Ioc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) (1/6)) (hη : η ≤ 1)
    {C : ℝ} (hC : 1 ≤ C) (hτ : 3*τ ≤ 1/2) (hB : 0 ≤ B)
    (J : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ M : ℝ in atTop, ∀ {ε H : ℝ} {k φ : ℝ → ℝ},
      let θ := bandExponent α c i
      let U := bandIterate S α ε M δ k J c
      let L := δ (i+1)*M
      (∀ y ∈ countDomain S M δ i, 0 < U i y) →
      bandRegular E3 S (countDomain S M δ i) (U i) →
      (∀ y ∈ countDomain S M δ i, relativeCurvatureRadius S y * ‖bandZ S (U i) θ y‖ ≤ B) →
      (∀ l < j, bandStepCosts S M δ l (initialWeight S α ε M) (U l) k α J c φ η C H τ) →
      ∀ A : Set E3, MeasurableSet A → A ⊆ S ∩ countBand M j →
      (∀ x ∈ A, bandCutoff (δ j*M) ≤ relativeCurvatureRadius S x) →
      ∀ P : E3 → ℝ, (∀ x ∈ A, P x ≤ relativeCurvatureRadius S x ^ (-η)) →
      (∫⁻ x in A ∩ bandExceptional S (U i) θ L J,
        E (U j x * relativeCurvatureRadius S x ^ (-2 : ℝ) * P x) ∂radialMeasure) ≤ E ξ := by
  obtain ⟨K,_,hw⟩ := band_rare_estimate hs hp h
  have hθ : |bandExponent α c i| ≤ 1 := by
    have hu : 0 < 1 - c := by linarith only [hc.2]
    rw [abs_of_pos (show 0 < bandExponent α c i from mul_pos ha.1 (pow_pos hu _))]
    exact (mul_le_of_le_one_right ha.1.le
      (pow_le_one₀ hu.le (sub_le_self 1 hc.1))).trans ha.2
  have he : (1+bandExponent α c i)*(1/20) + 2*c + 3/1000 < 1 := by
    linarith only [(abs_le.mp hθ).2,hc.2]
  have hD : 0 ≤ C ^ c / (1 - 3*τ) :=
    div_nonneg (Real.rpow_nonneg (by linarith only [hC]) _) (by linarith only [hτ])
  have ht := (band_rare_limit (hd (i+1)) he (K * exp ((B+1)/4096)) J).const_mul
    ((C ^ c / (1 - 3*τ))^(j-i))
  rw [mul_zero] at ht
  filter_upwards [hw hd hstep j,ht.eventually (gt_mem_nhds hξ)] with M hM hsmall
  intro ε H k φ θ U L hpos hreg hZ hcost A hA hsub hcut P hP
  exact (hM hij le_rfl (J := J) (ε := ε) (k := k) hc.1 hη hD hB hθ hpos hreg hZ
    hcost A hA hsub hcut P hP).trans (ENNReal.ofReal_le_ofReal (le_of_lt hsmall))

end RemovableSingularityLean.Weights
