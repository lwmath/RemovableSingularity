/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Variation of the radial scale ratio on the two paths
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

private theorem ratio_change {y w : E3} (hy : 0 < ‖y‖) (hw : 0 < ‖w‖)
    (hx : ‖x - z‖ ≤ ℓ * ‖x‖) (hy' : ‖y - w‖ ≤ 4 * ℓ * ‖y‖)
    (hℓ : 0 ≤ ℓ) (h₁ : ‖x‖ / ‖y‖ ≤ 2) (h₂ : ‖z‖ / ‖w‖ ≤ 2) :
    |‖x‖ / ‖y‖ - ‖z‖ / ‖w‖| ≤ 10*ℓ := by
  have he : ‖x‖ / ‖y‖ - ‖z‖ / ‖w‖ =
      ((‖x‖-‖z‖) + (‖w‖-‖y‖)*(‖z‖/‖w‖))/‖y‖ := by
    field_simp
    ring
  rw [he,abs_div,abs_norm,div_le_iff₀ hy]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖z‖ / ‖w‖),abs_sub_comm ‖w‖]
  refine (add_le_add ((abs_norm_sub_norm_le _ _).trans hx)
    (mul_le_mul ((abs_norm_sub_norm_le _ _).trans hy') h₂ (by positivity)
      (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hy).mp h₁) hℓ]

theorem band_path_ratio (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) (hd : ∀ i, 0 < δ i) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ {X : ℝ → E3} {q : ℝ → E3 → E3}
      {n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {ℓ : ℝ},
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (q t) n s a) →
      DifferentiableOn ℝ X I → 0 ≤ ℓ → ℓ ≤ 1/8 →
      (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0)) →
      ∀ j ∈ s, (∀ t ∈ I, |a j (X t)| ≤ bandIntermediate (δ (i+1)*M)) →
      let Y := fun t => bandPoint (X t) (n (X t)) (a j (X t))
      let b := fun t => ‖X t‖ / ‖Y t‖
      |b 0 - b 1| ≤ 10*ℓ ∧ |b 1| ≤ 2 := by
  filter_upwards [band_path_transport hs h hd N,
    band_path_differential hs h hd N (by norm_num : (0:ℝ) < 1/2)] with M hm hdif
  intro i hi X q n s a ℓ hf hX hℓ hu hv j hj ht Y b
  obtain ⟨hy,hd',hv',_⟩ := hm i hi hf hX hℓ hv j hj ht
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  have hb (t) (h : t ∈ I) : b t ≤ 2 := by
    have H : ‖Y t - X t‖ ≤ 1/2 * ‖X t‖ := by
      simpa only [Y,bandHit,Function.comp_apply,(hf t h).2.2.2.1] using
        (hdif i hi _ _ _ _ _ (hf t h) j hj (ht t h)).1
    apply (div_le_iff₀ (hy h).1.2.1).mpr
    linarith only [norm_le_norm_sub_add (X t) (Y t),norm_sub_rev (Y t) (X t),H]
  refine ⟨ratio_change (hy z).1.2.1 (hy o).1.2.1 ?_ ?_ hℓ (hb 0 z) (hb 1 o),
    by rw [abs_of_nonneg (show 0 ≤ b 1 by unfold b; positivity)]; exact hb 1 o⟩
  · have hmX : MapsTo X I S := fun u h => (hf u h).1.1.1
    refine (band_path_radii hp hmX hX hℓ (by linarith) hv o).1.trans ?_
    exact mul_le_mul_of_nonneg_left ((cappedRadius_le_cap (by positivity : 0 ≤ ‖X 0‖ / 100)
      S (X 0)).trans (by linarith only [norm_nonneg (X 0)])) hℓ
  have hmY : MapsTo Y I S := fun _ h => (hy h).1.1
  refine (band_path_radii hp hmY hd' (by positivity) (by linarith) hv' o).1.trans ?_
  exact mul_le_mul_of_nonneg_left ((cappedRadius_le_cap (by positivity : 0 ≤ ‖Y 0‖ / 100)
    S (Y 0)).trans (by linarith only [norm_nonneg (Y 0)])) (by positivity)


end RemovableSingularityLean.Weights
