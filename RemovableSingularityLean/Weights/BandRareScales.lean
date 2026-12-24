/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Radius comparisons on the ball used for the exceptional count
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

open AffineMap
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => cappedRadius S (‖x‖ / 100) x

variable {e : E3} {j : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {a₀ : ℝ}

variable {c y w : E3} {C K b : ℝ}

theorem band_rare_scales (hs : embedded_surface S) (h : bandNeighbors S)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ M : ℝ in atTop, ∀ x ∈ S ∩ initialBand M 0,
      bandCutoff (d*M) ≤ relativeCurvatureRadius S x →
      let T := bandLength (d*M)
      ∀ y ∈ S, ‖y-x‖ ≤ T * ‖x‖ →
        ‖x‖ ≤ 2*‖y‖ ∧ ‖y‖ ≤ 1/2 ∧
        T * ‖x‖ ≤ cappedRadius S (‖y‖/100) y / 16384 := by
  obtain ⟨_,_,_,_,hcomp⟩ := h
  filter_upwards [hcomp d hd 1 (1/2) (by norm_num),band_length_small hd,
    initial_small (by norm_num : (0:ℝ) < 1/4) 0,
    tube_ambient_separation (by norm_num : (1/1000:ℝ) < 1/20) hd 1
      (by norm_num : (0:ℝ) < 1/32768)] with M hm hT hh hsep
  intro x hx hcut T y hy hnear
  have hr := hx.2.1
  let s := cappedRadius S (‖x‖/100) x
  have hs' : 0 < s := cappedRadius_pos hs (by positivity) hx.1
  have hL : 0 < bandCutoff (d*M) := exp_pos _
  have ht : T * ‖x‖ ≤ 1 * bandIntermediate (d*M) * ‖x‖ := by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right hT.2 hr.le
  obtain ⟨h₁,h₂⟩ := (hm x hx).1 (by linarith only [hL,hcut]) y hy (hnear.trans ht)
  have hlo : 1/2 * ‖x‖ ≤ ‖y‖ := (le_div_iff₀ hr).mp (by linarith only [(abs_le.mp h₁).1])
  have hhi : ‖y‖ ≤ 3/2 * ‖x‖ := (div_le_iff₀ hr).mp (by linarith only [(abs_le.mp h₁).2])
  have hrad : 1/2 * s ≤ cappedRadius S (‖y‖/100) y :=
    (le_div_iff₀ hs').mp (by linarith only [(abs_le.mp h₂).1])
  have h₃ : bandCutoff (d*M) / 80 ≤ s / ‖x‖ := le_trans (by linarith only [hL]) hcut
  have h₄ := ht.trans (hsep hr h₃)
  exact ⟨by linarith only [hlo],by linarith only [hhi,(hh x hx.2).2.2],
    by linarith only [h₄,hrad]⟩


end RemovableSingularityLean.Weights
