/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRaise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Change in the raised logarithmic differential in initial radius units
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

open NormedSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

variable {S : Set E3} {c x e : E3} {j : Plane →ₗᵢ[ℝ] E3}
  {u v H : Plane → ℝ} {b : ℝ} {z : Plane}

theorem band_graph_raise {γ ℓ K : ℝ} {y : E3} {A B : Form}
    (hx : 0 < ‖x‖) (hb : 0 < b) (hcap : cappedRadius S (‖x‖ / 100) x = 16384 * b)
    (hγ : γ ≤ 1) (hℓ : 0 < ℓ) (hu : ℓ ≤ 1) (hd : ‖x - y‖ ≤ ℓ * ‖x‖)
    (hB : ‖B‖ ≤ K) (hAB : ‖A - B‖ ≤ K * (16384^γ + 4) * ℓ^γ) :
    relativeCurvatureRadius S x *
      ‖bandRaise x (b⁻¹ • A) - bandRaise y (b⁻¹ • B)‖ ≤
      16384*K*(16384^γ + 5)*ℓ^γ := by
  let L := (toDual ℝ E3).symm
  have he (z : E3) (T : Form) : bandRaise z (b⁻¹ • T) = b⁻¹ • ‖z‖ • L T := by
    rw [map_smul]; rfl
  have hK := (norm_nonneg _).trans hB
  have hl : ℓ ≤ ℓ^γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hℓ hu hγ
  have hv : ‖x‖ • L A - ‖y‖ • L B = ‖x‖ • L (A-B) + (‖x‖-‖y‖) • L B := by
    rw [map_sub,smul_sub,sub_smul,sub_add_sub_cancel]
  rw [he,he,← smul_sub,hv,norm_smul,Real.norm_of_nonneg (by positivity),
    relativeCurvatureRadius,hcap]
  have hdiff := (abs_norm_sub_norm_le _ _).trans (hd.trans (mul_le_mul_of_nonneg_right hl hx.le))
  have h₁ := norm_add_le (‖x‖ • L (A-B)) ((‖x‖-‖y‖) • L B)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hx.le,Real.norm_eq_abs,L.norm_map,L.norm_map] at h₁
  have h₂ := h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hAB hx.le)
    (mul_le_mul hdiff hB (norm_nonneg _) (by positivity)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ b⁻¹)) (by positivity : 0 ≤ 16384*b/‖x‖)).trans_eq ?_
  field_simp
  ring


end RemovableSingularityLean.Weights
