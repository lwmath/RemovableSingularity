/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathNormal
public import RemovableSingularityLean.Weights.BandRadialChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Radial and speed bounds at the initial scale of a lifted path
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

theorem band_path_radial (hs : embedded_surface S) (hp : proper_in S P₀)
    {q : ℝ → E3 → E3} (hf : ∀ t ∈ I, bandPathFrame S M δ i (X t) (q t) n s a)
    (hd : DifferentiableOn ℝ X I) (hℓ : 0 ≤ ℓ) (hu : ℓ ≤ 1/2)
    (hv : ∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * r₀) :
    let d := relativeCurvatureRadius S (X 0)
    d * ‖bandR S (X 0) - bandR S (X 1)‖ ≤ 6 * ℓ ∧
    ∀ t ∈ I, ‖derivWithin X I t‖ ≤ 2 * ℓ * d * ‖X t‖ := by
  intro d
  have hX : MapsTo X I S := fun t ht => (hf t ht).1.1.1
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  have hx : 0 < ‖X 0‖ := (hf 0 z).1.1.2.1
  have hy : 0 < ‖X 1‖ := (hf 1 o).1.1.2.1
  have he (t) (ht : t ∈ I) :=
    ((hf t ht).2.1.2.2.2.2.self_of_nhdsWithin (hX ht)).1
  have hr : r₀ ≤ ‖X 0‖ :=
    (cappedRadius_le_cap (by positivity : 0 ≤ ‖X 0‖ / 100) S (X 0)).trans (by linarith only [hx])
  constructor
  · have hb := ((band_path_radii hp hX hd hℓ hu hv o).1).trans (mul_le_mul_of_nonneg_left hr hℓ)
    have h₁ : d ≤ 1 := (div_le_iff₀ hx).mpr (by rwa [one_mul])
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
      (band_radial_change hs (hX z) (hX o) hx hy (he 0 z) (he 1 o) hb
        (band_path_normal hs hp hf hd hℓ hu hv))
  intro t ht
  have h₀ : 0 ≤ d := div_nonneg ENNReal.toReal_nonneg hx.le
  have h₂ : d * ‖X 0‖ = r₀ := div_mul_cancel₀ _ hx.ne'
  refine (hv t ht).trans ?_
  rw [← h₂]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (band_path_radii hp hX hd hℓ hu hv ht).2.2 h₀) hℓ).trans_eq (by ring)

end RemovableSingularityLean.Weights
