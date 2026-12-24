/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCentralReturn
public import RemovableSingularityLean.Weights.BandExceptional
public import RemovableSingularityLean.Weights.BandDisks
public import RemovableSingularityLean.Weights.BandMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cover a small ball using exactly the central labels of the exceptional count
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

theorem band_central_label (hs : embedded_surface S) (hx : x ∈ S)
    (hr : 0 < ‖x‖) (hT : 0 < T)
    (hn : gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x)
    (hz : z ∈ S) (h : z = x ∨ tubeNormalStep S (T/8*‖x‖) x z) :
    ∃ t ∈ bandAtoms S x (n x) T, |t| ≤ T/8 ∧ bandPoint x (n x) t = z := by
  rcases h with rfl|⟨m,hm,r,hr',rfl⟩
  · exact ⟨0,⟨by simpa using hT.le,by simpa [bandPoint] using hz⟩,
      by rw [abs_zero]; positivity,by simp [bandPoint]⟩
  have hn' : ‖n x‖ = 1 := by
    have H := norm_gapBaseNormal hs hx
    rcases hn with h|h <;> simpa only [h,norm_neg] using H
  have hm' : m = n x ∨ m = -n x := by
    rcases hm with h|h <;> rcases hn with h'|h' <;> simp [h,h']
  obtain ⟨he,habs⟩ := band_path_coordinate hr hn' hm' hr'.1
  have ht := (mul_le_mul_iff_left₀ hr).mp (habs.trans_le hr'.2)
  exact ⟨_,⟨ht.trans (by linarith only [hT]),he.symm ▸ hz⟩,ht,he⟩

theorem band_central_size (hC : 1 ≤ C) (hT : 0 < T) (hr : 0 < ‖x‖)
    (hnear : ‖y-x‖ ≤ T/(8*C)*‖x‖) :
    C * ‖y-x‖ ≤ T/8*‖x‖ ∧ 3*((1+C)*‖y-x‖) < T*‖x‖ := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have h₀ : C * ‖y-x‖ ≤ T/8*‖x‖ :=
    (mul_le_mul_of_nonneg_left hnear hc.le).trans_eq (by field_simp)
  exact ⟨h₀,by linarith only [h₀,mul_le_mul_of_nonneg_right hC (norm_nonneg (y-x)),mul_pos hT hr]⟩


end RemovableSingularityLean.Weights
