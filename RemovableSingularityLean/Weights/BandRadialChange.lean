/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRadialProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Change of the projected radial vector along a chart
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

theorem band_unit_change {y : E3} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x-y‖ := by
  let v := ‖y‖⁻¹ • y
  have he : ‖y‖ • v = y := smul_inv_smul₀ hy.ne' y
  have hu : ‖v‖ = 1 := by
    rw [show v = ‖y‖⁻¹ • y from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hy.le),
      inv_mul_cancel₀ hy.ne']
  have hb : ‖y - ‖x‖ • v‖ ≤ ‖x-y‖ := by
    rw [show y - ‖x‖ • v = (‖y‖-‖x‖) • v by rw [sub_smul,he],norm_smul,hu,mul_one,
      Real.norm_eq_abs,abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  have H := norm_smul ‖x‖ (‖x‖⁻¹ • x - ‖y‖⁻¹ • y)
  rw [Real.norm_of_nonneg hx.le] at H
  rw [← H,smul_sub,smul_inv_smul₀ hx.ne',two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add le_rfl hb)

theorem band_projection_change {u v w : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) : ‖svProj u w - svProj v w‖ ≤ 2 * ‖u-v‖ := by
  have he : svProj u w - svProj v w = ⟪v-u,w⟫ • v + ⟪u,w⟫ • (v-u) := by
    change w - ⟪u,w⟫ • u - (w - ⟪v,w⟫ • v) = _
    rw [inner_sub_left]
    module
  rw [he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,hv,mul_one]
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans_eq (by rw [hw,mul_one,norm_sub_rev])
  rw [norm_smul,norm_sub_rev v u]
  exact mul_le_of_le_one_left (norm_nonneg _) ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans_eq
    (by rw [hu,hw,mul_one]))

theorem band_radial_change (hs : embedded_surface S) {y u v : E3}
    (hxs : x ∈ S) (hys : y ∈ S) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hu : gapBaseNormal S x x = u ∨ gapBaseNormal S x x = -u)
    (hv : gapBaseNormal S y y = v ∨ gapBaseNormal S y y = -v)
    (hℓ : ‖x - y‖ ≤ ℓ * ‖x‖) (hd : ‖u-v‖ ≤ 2*ℓ) :
    ‖bandR S x - bandR S y‖ ≤ 6 * ℓ := by
  have hh {z w : E3} (hz : z ∈ S) (hw : gapBaseNormal S z z = w ∨ gapBaseNormal S z z = -w) :
      ‖w‖ = 1 ∧ svProj (gapBaseNormal S z z) = svProj w := by
    have H := norm_gapBaseNormal hs hz
    rcases hw with h|h
    · exact ⟨h ▸ H,by rw [h]⟩
    refine ⟨by rwa [h,norm_neg] at H,?_⟩
    rw [h]
    ext a : 1
    change a - ⟪-w,a⟫ • -w = a - ⟪w,a⟫ • w
    rw [inner_neg_left,neg_smul,smul_neg,neg_neg]
  obtain ⟨hu₁,he⟩ := hh hxs hu
  obtain ⟨hv₁,he'⟩ := hh hys hv
  rw [band_radial_projection hs hxs hx,band_radial_projection hs hys hy,he,he']
  refine (norm_sub_le_norm_sub_add_norm_sub _ (svProj u (‖y‖⁻¹ • y)) _).trans ?_
  rw [← map_sub,show 6*ℓ = 2*ℓ + 2*(2*ℓ) by ring]
  refine add_le_add ((tube_proj_le hu₁ _).trans ?_) ?_
  · apply (mul_le_mul_iff_right₀ hx).mp
    exact (band_unit_change hx hy).trans (by linarith only [hℓ])
  have hw : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hy.le),inv_mul_cancel₀ hy.ne']
  exact (band_projection_change hu₁ hv₁ hw).trans (by linarith only [hd])

end RemovableSingularityLean.Weights
