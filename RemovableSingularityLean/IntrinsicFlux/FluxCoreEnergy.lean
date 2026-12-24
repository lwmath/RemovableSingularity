/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxMomentsCover
public import RemovableSingularityLean.IntrinsicFlux.FluxRayMoments
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inverse radius integral on all closed cores

§5. On the core union the inverse bound is pointwise.
Its square is controlled by the zeroth order part of the energy.
There is no sum of overlapping neighborhoods in this step.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory

private theorem flux_inverse_square {s b a c g : ℝ} (hs : 0 ≤ s)
    (hi : s⁻¹ ≤ c * (1+a)) :
    b ^ 2 / s ^ 2 ≤ 2 * c ^ 2 * (g ^ 2 + (1+a ^ 2) * b ^ 2) := by
  have hh := pow_le_pow_left₀ (inv_nonneg.mpr hs) hi 2
  have ha : (1+a)^2 ≤ 2 * (1+a^2) := by nlinarith [sq_nonneg (a-1)]
  calc
    _ = b ^ 2 * (s⁻¹) ^ 2 := by rw [div_eq_mul_inv,inv_pow]
    _ ≤ b ^ 2 * (c * (1+a))^2 := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ ≤ b ^ 2 * (c ^ 2 * (2 * (1+a^2))) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) (sq_nonneg _)
    _ = 2 * c ^ 2 * ((1+a ^ 2) * b ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

theorem flux_core_energy {S P : Set E3} {d k : ℝ} (hs : embedded_surface S)
    (hP : P.Finite) (hPS : P ⊆ S) (hd : 0 < d) (hk : 0 < k)
    (hinv : ∀ p ∈ P, ∀ x ∈ S, D S p x ≤ E (2 * (k * R S d p / 20)) →
      (fluxRadius S P d k x)⁻¹ ≤ 40 / (k * d) * (1 + gapBaseCurvature S x))
    (f : E3 → ℝ) :
    (∫⁻ y in S \ fluxOmega S P d k, E (f y ^ 2 / fluxRadius S P d k y ^ 2) ∂surfaceMeasure E3) ≤
      E (2 * (40 / (k * d)) ^ 2) * ∫⁻ y in S \ fluxOmega S P d k, fluxEnergy S f y ∂surfaceMeasure E3 := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' ((measurableSet_gap_surface hs).diff (measurableSet_fluxOmega hs hP)) ?_
  intro x hx
  obtain ⟨hx,hn⟩ := hx
  have hu : ¬ ∀ p ∈ P, E (k * R S d p / 20) < D S p x := fun h => hn ⟨hx,h⟩
  push Not at hu
  obtain ⟨p,hp,h⟩ := hu
  have hl : 0 < k * R S d p / 20 :=
    div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp))) (by norm_num)
  have hi := hinv p hp x hx (h.trans (ENNReal.ofReal_le_ofReal (by linarith only [hl])))
  unfold fluxEnergy
  rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * (40 / (k*d))^2 by positivity)]
  exact ENNReal.ofReal_le_ofReal (flux_inverse_square ENNReal.toReal_nonneg hi)

end RemovableSingularityLean.IntrinsicFlux
