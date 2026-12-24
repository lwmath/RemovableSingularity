/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathRadii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The same short path lies inside every recentered lifting disk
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

theorem band_path_window (hs : embedded_surface S) (hp : proper_in S P₀)
    (hX : MapsTo X I (countDomain S M δ (i+1)))
    (hd : DifferentiableOn ℝ X I) (hℓ : 0 < ℓ) (hu : ℓ ≤ 1/524288)
    (hv : ∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * r₀) :
    ∀ a ∈ I, ∀ t ∈ I,
      intrinsicEDist S (X a) (X t) <
        ENNReal.ofReal (cappedRadius S (‖X a‖ / 100) (X a) / 16384 / 2) ∧
      ‖X a‖ ≤ 2 * ‖X t‖ := by
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have hx : 0 < ‖X 0‖ := (hX z).1.2.1
  have hS : MapsTo X I S := fun _ h => (hX h).1.1
  have hr : 0 < r₀ := cappedRadius_pos hs (by positivity) (hS z)
  have hc : r₀ ≤ ‖X 0‖ / 100 := cappedRadius_le_cap (by positivity) _ _
  let K : ℝ≥0 := ⟨ℓ * r₀,mul_nonneg hℓ.le hr.le⟩
  have hL : LipschitzOnWith K X I :=
    (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_derivWithin_le hd (fun t h => hv t h)
  have hb (t) (ht : t ∈ I) : intrinsicEDist S (X 0) (X t) ≤ ENNReal.ofReal (ℓ * r₀) := by
    have hsub : Icc (0:ℝ) t ⊆ I := Icc_subset_Icc_right ht.2
    have he := intrinsicEDist_le_of_lipschitzOnWith ht.1 (hS.mono_left hsub) (hL.mono hsub)
    exact he.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right K.coe_nonneg ht.2))
  intro a ha t ht
  have h₁ : ℓ ≤ 1/2 := by linarith only [hu]
  obtain ⟨ha',hr',_⟩ := band_path_radii hp hS hd hℓ.le h₁ hv ha
  have ht' := (band_path_radii hp hS hd hℓ.le h₁ hv ht).1
  have hl := mul_le_mul_of_nonneg_right hu hr.le
  constructor
  · have hh := (intrinsicEDist_triangle S (X a) (X 0) (X t)).trans
      (add_le_add ((intrinsicEDist_comm _ _ _).trans_le (hb a ha)) (hb t ht))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
    refine hh.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ?_).mpr ?_)
    · linarith only [hr,hr']
    linarith only [hr,hr',hl]
  linarith only [ha',ht',hl,hc,hx,norm_le_norm_sub_add (X a) (X 0),norm_sub_rev (X 0) (X a),
    norm_le_norm_sub_add (X 0) (X t)]


end RemovableSingularityLean.Weights
