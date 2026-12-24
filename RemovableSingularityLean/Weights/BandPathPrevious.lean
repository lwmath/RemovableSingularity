/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder control of the previous field at the moving hits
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

/-- The path length is measured in units of the initial capped radius. -/
@[expose] def bandPathModulus (S U : Set E3) (Z : E3 → E3) (γ η C : ℝ) : Prop :=
  ∀ (X : ℝ → E3), MapsTo X I U → DifferentiableOn ℝ X I →
  ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ η →
    (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0)) →
    relativeCurvatureRadius S (X 0) * ‖Z (X 0) - Z (X 1)‖ ≤ C * ℓ^γ

theorem band_path_previous (hs : embedded_surface S) (h : bandNeighbors S)
    (hd : ∀ i, 0 < δ i) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ {X : ℝ → E3} {q : ℝ → E3 → E3}
      {n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {ℓ γ η C : ℝ} {Z : E3 → E3},
      bandPathModulus S (countDomain S M δ i) Z γ η C →
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (q t) n s a) →
      DifferentiableOn ℝ X I → 0 < ℓ → 4 * ℓ ≤ η →
      (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0)) →
      ∀ j ∈ s, (∀ t ∈ I, |a j (X t)| ≤ bandIntermediate (δ (i+1)*M)) →
      let Y := fun t => bandPoint (X t) (n (X t)) (a j (X t))
      relativeCurvatureRadius S (X 0) * ‖Z (Y 0) - Z (Y 1)‖ ≤ (4*C*4^γ)*ℓ^γ := by
  filter_upwards [band_path_transport hs h hd N] with M hm
  intro i hi X q n s a ℓ γ η C Z hZ hf hX hℓ hη hv j hj ht Y
  obtain ⟨hy,hd',hv',hr⟩ := hm i hi hf hX hℓ.le hv j hj ht
  have H := hZ Y hy hd' _ (by positivity) hη hv'
  refine (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hℓ.le]
  ring


end RemovableSingularityLean.Weights
