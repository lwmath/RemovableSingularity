/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCoeffContinuous
public import RemovableSingularityLean.IntrinsicFlux.FluxFrameVariations

/-!
# Uniform radial derivative error

§5. The explicit position derivative and the stationary
trace contribution depend on position, normal and frame alone. Their
sum is bounded on the compact set of frames before choosing a surface.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Vec" => Fin 2 → ℝ

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "U" => ball (0 : E3) 1

/-- The two terms left after the angular covectors have been removed. -/
@[expose] noncomputable def fluxRadialError (F : E3 → E3 → ℝ) (p : Data) : ℝ :=
  let P := fluxFrameP F p
  let H := fluxNormalChange F p.1.1 p.1.2 p.2
  let z : Vec := fun i => fluxJP P i 1
  fluxDA P 0 (fluxFrameChange F p.1.1 p.1.2 p.2 (p.2 0) 0) +
    joH F p.1 / (Real.sqrt P.det * P 1 1) * fluxDRho P (H z)

theorem flux_radial_error_continuous {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ContinuousOn (fluxRadialError F) fluxFrames := by
  intro p hp
  obtain ⟨hd,he,hH,hP,hC⟩ := flux_frame_variations hl hf hell p hp
  let P := fluxFrameP F
  let z := fun q i => fluxJP (P q) i 1
  have hv (i : Fin 2) : ContinuousAt (fun q : Data => q.2 i) p :=
    ((continuous_apply i).comp continuous_snd).continuousAt
  have hz₀ : ContinuousAt (fun q => z q 0) p := (hP 1 1).neg
  have hz₁ : ContinuousAt (fun q => z q 1) p := hP 0 1
  have hw := (hz₀.smul (hv 0)).add (hz₁.smul (hv 1))
  have hpos := flux_coeff_continuous hP (hC (hv 0) (continuousAt_const (y := (0 : E3)))) hd he
  have htr := flux_coeff_continuous hP (hC (continuousAt_const (y := (0 : E3))) hw) hd he
  have hdiv := hH.div (hpos.1.mul (hP 1 1))
    (mul_ne_zero (Real.sqrt_pos.mpr hd).ne' he.ne')
  exact (hpos.2.2.add (hdiv.mul htr.2.1)).continuousWithinAt

theorem flux_radial_error_bound {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ fluxFrames, |fluxRadialError F p| ≤ C := by
  obtain ⟨C,hC⟩ := flux_frames_compact.exists_bound_of_continuousOn
    (flux_radial_error_continuous hl hf hell)
  refine ⟨max 1 C,one_pos.trans_le (le_max_left _ _),fun p hp => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC p hp).trans (le_max_right _ _)

end RemovableSingularityLean.IntrinsicFlux
