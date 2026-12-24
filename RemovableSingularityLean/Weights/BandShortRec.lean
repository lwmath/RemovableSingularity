/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHolderRec
public import RemovableSingularityLean.Weights.BandPathRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder recursion on a short path in curvature radius units

§6. The coefficient error is linear in length and
the moving field error has the original exponent. Neither depends
on the cardinality or the minimum spacing of the common list.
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

local notation "I" => Set.Icc (0:ℝ) 1

theorem band_short_rec (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S U : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {W : E3 → ℝ}
      {θ c J ℓ B ρ γ : ℝ} {s : Finset ℝ} {X : ℝ → E3} {p : ℝ → E3 → E3}
      {n : E3 → E3} {a : ℝ → E3 → ℝ}, embedded_surface S → proper_in S P₀ →
      (∀ y ∈ countDomain S M δ i, 0 < W y) → bandRegular E3 S (countDomain S M δ i) W →
      0 < θ → θ ≤ 1 → 1 ≤ J → 0 ≤ c →
      let L := δ (i+1)*M
      let Φ := countPhi S W k θ L J
      let d := relativeCurvatureRadius S (X 0)
      let V := fun t => bandPatchV S W θ (p t) n a (X t)
      let Y := fun t => bandPatchY (p t) a (X t)
      0 < countNormalizer U W Φ c →
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (p t) n s a) →
      DifferentiableOn ℝ X I → 0 < ℓ → ℓ ≤ 1/2 → γ ≤ 1 →
      (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0)) →
      1 ≤ B → (∀ t ∈ I, ∀ j ∈ s, d * ‖V t j‖ ≤ B) →
      (∀ t ∈ I, ∀ j ∈ s, j ≠ 0 → d * ‖Y t j‖ ≤ B) → 6 ≤ ρ →
      (∀ j ∈ s, d * ‖V 0 j - V 1 j‖ ≤ ρ * ℓ^γ) →
      (∀ j ∈ s, j ≠ 0 → d * ‖Y 0 j - Y 1 j‖ ≤ ρ * ℓ^γ) →
      d * ‖bandZ S W θ (X 0) - bandZ S W θ (X 1)‖ ≤ ρ * ℓ^γ →
      let F := countWeight U W Φ c
      d * ‖bandZ S F ((1-c)*θ) (X 0) - bandZ S F ((1-c)*θ) (X 1)‖ ≤
        (ρ + 3*c*(4*C*B^2 + ρ))*ℓ^γ := by
  obtain ⟨C,hC,h⟩ := band_scaled_rec hk hs hn hone
  refine ⟨C,hC,?_⟩
  intro S U M δ i W θ c J ℓ B ρ γ s X p n a hS hp hw hreg hθ hθ' hJ hc L Φ d V Y
    hz hf hd hℓ hℓ' hγ hv hB hV hY hρ dv dy dw F
  obtain ⟨dr,hv'⟩ := band_path_radial hS hp hf hd hℓ.le hℓ' hv
  have hl : ℓ ≤ ℓ^γ := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hℓ
      (show ℓ ≤ 1 by linarith only [hℓ']) hγ
  have hρ' : 0 ≤ ρ := by linarith only [hρ]
  have he := h (X := X) (p := p) (n := n) (a := a) hS hw hreg hθ hθ' hJ hc hz hf hd
    (by positivity) hv' hB hV hY (mul_nonneg hρ' (rpow_nonneg hℓ.le γ)) dv dy
    (dr.trans (mul_le_mul hρ hl hℓ.le hρ'))
  refine he.trans ((add_le_add dw
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
      (show 0 ≤ 2*C*B^2 by positivity)) le_rfl) (by positivity : 0 ≤ 3*c))).trans_eq ?_)
  ring


end RemovableSingularityLean.Weights
