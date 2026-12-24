/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSmoothInputs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Smooth averaging on frame orbits

§5. The centred weight t − π produces a primitive
without a choice of angular origin. Its size depends only on the
size of the approximating covector, independently of its derivatives.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

/-- Circle mean at a frame, in the ambient dual space. -/
@[expose] noncomputable def fluxOrbitMean (A : Data → Cov) (p : Data) : Cov :=
  (2*π)⁻¹ • ∫ t in (0 : ℝ)..2*π, A (fluxOrbit p t)

/-- Weighted circle average for the angular primitive. -/
@[expose] noncomputable def fluxPrimitive (A : Data → Cov) (p : Data) : Cov :=
  (2*π)⁻¹ • ∫ t in (0 : ℝ)..2*π, (t-π) • A (fluxOrbit p t)

theorem flux_primitive_smooth {A : Data → Cov} (ha : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fluxPrimitive A) := by
  have hh : ContDiff ℝ ∞ (fun q : Data × ℝ => (q.2-π) • A (fluxOrbit q.1 q.2)) :=
    (contDiff_snd.sub contDiff_const).smul (ha.comp flux_orbit_smooth)
  exact (contDiff_const (c := (2*π)⁻¹)).smul
    (ContDiff.parametric_intervalIntegral (μ := MeasureTheory.volume) (a := 0) (b := 2*π)
      (n := ⊤) hh)

theorem flux_circle_bound {f : ℝ → Cov} {M : ℝ}
    (h : ∀ t ∈ Ioc (0 : ℝ) (2*π), ‖f t‖ ≤ M) :
    ‖(2*π)⁻¹ • ∫ t in (0 : ℝ)..2*π, f t‖ ≤ M := by
  have hp : 0 < 2 * π := by positivity
  have h' : ∀ t ∈ uIoc (0 : ℝ) (2*π), ‖f t‖ ≤ M := by rwa [uIoc_of_le hp.le]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const h'
  rw [sub_zero,abs_of_pos hp] at hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm (2*π) M]
  exact hi

theorem flux_primitive_bounds {A : Data → Cov} {M : ℝ}
    (h : ∀ p ∈ fluxFrames, ‖A p‖ ≤ M) {p : Data} (hp : p ∈ fluxFrames) :
    ‖fluxOrbitMean A p‖ ≤ M ∧ ‖fluxPrimitive A p‖ ≤ π * M := by
  refine ⟨flux_circle_bound fun t _ => h _ (flux_orbit_mem hp t),flux_circle_bound ?_⟩
  intro t ht
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩)
    (h _ (flux_orbit_mem hp t)) (norm_nonneg _) Real.pi_pos.le

end RemovableSingularityLean.IntrinsicFlux
