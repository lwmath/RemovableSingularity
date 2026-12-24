/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareArea
public import RemovableSingularityLean.Weights.BandWeightComparison
public import RemovableSingularityLean.Weights.BandDiskCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted radial area of a single sheet in a counting ball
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

open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem band_rare_patch {A : Set E3} {D : ℝ} (hA : MeasurableSet A)
    (hr : 0 < ‖x‖) (hD : 0 < D) (hz : 0 ≤ W z)
    (ha : μ A ≤ E (B * (T * ‖x‖)^2))
    (h : ∀ y ∈ A, ‖x‖ ≤ 2*‖y‖ ∧ W y ≤ D * W z) :
    (∫⁻ y in A, E (W y) ∂radialMeasure) ≤ E ((4*D*B*T^2) * W z) := by
  have hd : Measurable (fun y : E3 => E (‖y‖ ^ (-2 : ℝ))) :=
    (measurable_norm.pow_const (-2 : ℝ)).ennreal_ofReal
  let a := 4 * (D * W z) / ‖x‖^2
  have ha' : 0 ≤ a := by unfold a; positivity
  have he : (4*D*B*T^2) * W z = a * (B * (T * ‖x‖)^2) := by
    unfold a
    field_simp
  rw [he,ENNReal.ofReal_mul ha',radialMeasure,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hd _ hA
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine le_trans ?_ (mul_le_mul_right ha (E a))
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hA] with y hy
  obtain ⟨hl,hu⟩ := h y hy
  have hy' : 0 < ‖y‖ := by linarith only [hl,hr]
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [rpow_neg hy'.le,rpow_two,inv_mul_eq_div]
  refine (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans ?_
  unfold a
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hl 2) (mul_nonneg hD.le hz)
  linarith only [he']


end RemovableSingularityLean.Weights
