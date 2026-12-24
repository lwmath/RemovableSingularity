/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrame
public import RemovableSingularityLean.Weights.InitialRadius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Radius control along a path of bounded speed

§6. Measure speed in units of the capped curvature
radius at the initial point.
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

theorem band_path_radii (hp : proper_in S P₀) (hX : MapsTo X I S)
    (hd : DifferentiableOn ℝ X I) (hℓ : 0 ≤ ℓ) (hu : ℓ ≤ 1/2)
    (hv : ∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * r₀) {t : ℝ} (ht : t ∈ I) :
    ‖X 0 - X t‖ ≤ ℓ * r₀ ∧
    r₀ ≤ 2 * cappedRadius S (‖X t‖ / 100) (X t) ∧ ‖X 0‖ ≤ 2 * ‖X t‖ := by
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have hr : 0 ≤ r₀ := ENNReal.toReal_nonneg
  let K : ℝ≥0 := ⟨ℓ * r₀,mul_nonneg hℓ hr⟩
  have hL : LipschitzOnWith K X I :=
    (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_derivWithin_le hd (fun t h => hv t h)
  have hsub : Icc (0:ℝ) t ⊆ I := Icc_subset_Icc_right ht.2
  have he := intrinsicEDist_le_of_lipschitzOnWith ht.1 (hX.mono_left hsub) (hL.mono hsub)
  have hb : intrinsicEDist S (X 0) (X t) ≤ ENNReal.ofReal (ℓ * r₀) :=
    he.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right K.coe_nonneg ht.2))
  have hδ := (initial_radius_lipschitz hp (hX z) (hX ht)).trans hb
  have hd' := (edist_le_intrinsicEDist S (X 0) (X t)).trans hb
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff (mul_nonneg hℓ hr)] at hδ
  rw [edist_dist,dist_eq_norm,ENNReal.ofReal_le_ofReal_iff (mul_nonneg hℓ hr)] at hd'
  have hu' := mul_le_mul_of_nonneg_right hu hr
  refine ⟨hd',?_,?_⟩
  · linarith only [hu',(le_abs_self _).trans hδ]
  have hc := cappedRadius_le_cap (by positivity : 0 ≤ ‖X 0‖ / 100) S (X 0)
  linarith only [hu',hc,hd',norm_le_norm_sub_add (X 0) (X t),norm_nonneg (X 0)]

end RemovableSingularityLean.Weights
