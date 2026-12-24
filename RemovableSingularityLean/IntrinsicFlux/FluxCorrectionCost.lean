/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCellTurn
public import RemovableSingularityLean.IntrinsicFlux.FluxRayMoments
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy majorant for the radial correction

§5. Charge the polar defect against its second
moment. Keep the two inverse-radius terms separate, so that
the smoothing error retains its small coefficient.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

/-- Pointwise error after multiplying the polar cancellation by the square of the test. -/
@[expose] noncomputable def fluxCorrectionCost (S : Set E3) (s f : E3 → ℝ)
    (L M C σ : ℝ) (x : E3) : ℝ≥0∞ :=
  let k := gapBaseCurvature S x
  E (f x ^ 2 * (2*L*(k^2+k) + |fluxError S s x| * (2*M*k) + (C + σ*k)/s x))

private theorem flux_cost_bound {L M C σ k s : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hs : 0 < s) (f g u : ℝ) :
    f^2 * (2*L*(k^2+k) + |u| * (2*M*k) + (C + σ*k)/s) ≤
      (4*L+M) * (g^2 + (1+k^2)*f^2) + M * (f^2 * (|u|/s+u^2)) +
        C * (f^2/s) + σ * (|f/s| * (|f| * k)) := by
  have ha : 2*L*(k^2+k) ≤ 4*L*(1+k^2) := by
    have hh : k^2 + k ≤ 2*(1+k^2) := by nlinarith only [sq_nonneg (k-1),sq_nonneg k]
    nlinarith only [mul_le_mul_of_nonneg_left hh hL]
  have hb : |u| * (2*M*k) ≤ M*(k^2 + u^2) := by
    have hh := mul_nonneg hM (sq_nonneg (|u|-k))
    rw [sub_sq,sq_abs] at hh
    linarith only [hh]
  have hu : 0 ≤ M * (f^2 * (|u|/s)) := by positivity
  have hg : 0 ≤ (4*L+M)*g^2 := by positivity
  have hf : 0 ≤ M*f^2 := by positivity
  have he : |f/s| * (|f| * k) = f^2*k/s := by
    rw [abs_div,abs_of_pos hs,← sq_abs f]
    ring
  rw [he,add_div]
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [mul_le_mul_of_nonneg_left (add_le_add ha hb) (sq_nonneg f),hu,hg,hf]

theorem flux_correction_cost {S : Set E3} {s f : E3 → ℝ} {x : E3} {L M C σ : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hs : f x ≠ 0 → 0 < s x) :
    fluxCorrectionCost S s f L M C σ x ≤
      E (4*L+M) * fluxEnergy S f x + E M * fluxMoments S s f x +
        E C * E (f x^2 / s x) + E σ * E (|f x / s x| * (|f x| * gapBaseCurvature S x)) := by
  by_cases hz : f x = 0
  · simp [fluxCorrectionCost,hz]
  have hp := hs hz
  have hk := gapBaseCurvature_nonneg S x
  have h := flux_cost_bound (C := C) (σ := σ) (k := gapBaseCurvature S x)
    hL hM hp (f x) ‖gapBaseGradient S f x‖ (fluxError S s x)
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hM,ENNReal.ofReal_mul hC,
    ENNReal.ofReal_mul hσ]
  rfl


end RemovableSingularityLean.IntrinsicFlux
