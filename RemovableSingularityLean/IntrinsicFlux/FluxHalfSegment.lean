/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftCS
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import RemovableSingularityLean.IntrinsicFlux.FluxArcVariation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-!
# Oscillation on the first half of a segment

§5. The speed on a segment from a point of the chart
disk to the midpoint is at most the radius. Apply absolute continuity
and Cauchy–Schwarz on the unit time interval.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "D" => fderiv ℝ

theorem flux_half_segment {R : ℝ} {x z : Plane} {f : Plane → ℝ} {L : ℝ≥0}
    (hx : x ∈ ball 0 R) (hz : z ∈ ball 0 R) (hf : LipschitzOnWith L f (ball 0 R)) :
    let g := fun t : ℝ => x + t • ((1 / 2 : ℝ) • (z - x))
    (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), DifferentiableAt ℝ f (g t)) →
    E ((f x - f (g 1)) ^ 2) ≤ E (R ^ 2) *
      ∫⁻ t in Ioc (0 : ℝ) 1, E (‖D f (g t)‖ ^ 2) := by
  intro g hd
  let v := (1 / 2 : ℝ) • (z - x)
  have hv : ‖v‖ ≤ R := by
    rw [mem_ball_zero_iff] at hx hz
    rw [show v = (1 / 2 : ℝ) • (z - x) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [norm_sub_le z x, hx, hz]
  have hmap : MapsTo g (Icc 0 1) (ball 0 R) := by
    intro t ht
    apply (convex_ball (0 : Plane) R).segment_subset hx hz
    rw [segment_eq_image']
    refine ⟨t * (1 / 2), ⟨by linarith only [ht.1], by linarith only [ht.2]⟩, ?_⟩
    exact congrArg (x + ·) (mul_smul t (1 / 2 : ℝ) (z - x))
  have hg : LipschitzOnWith ‖v‖₊ g (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
    change dist (x + s • v) (x + t • v) ≤ ‖v‖ * dist s t
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, mul_comm, dist_eq_norm]
  let w := fun t => E |deriv (f ∘ g) t|
  have hw : Measurable w := (continuous_abs.measurable.comp
    (measurable_deriv (f ∘ g))).ennreal_ofReal
  have ha := flux_arc_variation zero_le_one (hf.comp hg hmap) (w := w)
    (ae_of_all _ fun _ _ => le_rfl)
  have h0 : g 0 = x := by simp [g]
  rw [Function.comp_apply, Function.comp_apply, h0, abs_sub_comm] at ha
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
  refine (pow_le_pow_left₀ zero_le ha 2).trans ((flux_shift_cs hw.aemeasurable).trans ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hd] with t ht
  have hg' : HasDerivAt g v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hd' := (ht.hasFDerivAt.comp_hasDerivAt t hg').deriv
  unfold w
  rw [hd', ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, ← Real.norm_eq_abs]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [mul_comm]
  exact ((D f (g t)).le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

end RemovableSingularityLean.IntrinsicFlux
