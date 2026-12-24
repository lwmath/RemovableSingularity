/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandInitialModulus
public import RemovableSingularityLean.Weights.BandShiftChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Restoring the radial term in the Hölder estimate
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

theorem band_path_centered (hs : embedded_surface S) (hp : proper_in S P₀)
    {γ η H : ℝ} (hγ : γ ≤ 1) (hη : η ≤ 1/2) (hθ : |θ| ≤ 1)
    (h : bandPathModulus S (countDomain S M δ i) (bandZ S W 0) γ η H) :
    bandPathModulus S (countDomain S M δ i) (bandZ S W θ) γ η (H+6) := by
  intro X hu hd ℓ hℓ h₁ hv
  have hX : MapsTo X I S := fun _ h => (hu h).1.1
  have hx : 0 < ‖X 0‖ := (hu (left_mem_Icc.mpr zero_le_one)).1.2.1
  have hy : 0 < ‖X 1‖ := (hu (right_mem_Icc.mpr zero_le_one)).1.2.1
  have hr : cappedRadius S (‖X 0‖ / 100) (X 0) ≤ ‖X 0‖ :=
    (cappedRadius_le_cap (by positivity : 0 ≤ ‖X 0‖ / 100) S (X 0)).trans (by linarith only [hx])
  have hd' : relativeCurvatureRadius S (X 0) ≤ 1 := (div_le_one hx).mpr hr
  have h₂ := h₁.trans hη
  have hxy := (band_path_radii hp hX hd hℓ.le h₂ hv (right_mem_Icc.mpr zero_le_one)).1.trans
    (mul_le_mul_of_nonneg_left hr hℓ.le)
  have hR := band_initial_radial hs hp hX hd hℓ.le h₂ hv hx hy hxy
  have hpos := cappedRadius_pos hs (show 0 < ‖X 0‖/100 by positivity)
    (hX (left_mem_Icc.mpr zero_le_one))
  exact band_shift_change (div_nonneg hpos.le hx.le) (by simpa using hθ) hℓ
    (by linarith only [h₂]) hγ ((mul_le_of_le_one_left (norm_nonneg _) hd').trans hR)
    (h X hu hd ℓ hℓ h₁ hv)


end RemovableSingularityLean.Weights
