/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHalfAverage
public import RemovableSingularityLean.IntrinsicFlux.FluxHalfSlices
import RemovableSingularityLean.IntrinsicFlux.FluxHalfSegment
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Square oscillation of the test on a tangent disk

§5. The two half-chords meet at their common midpoint.
Their separate estimates yield a reference value for the whole disk.
Use the same normalized Hausdorff measure on both sides.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure Plane
local notation "D" => fderiv ℝ

attribute [local instance] sv_plane_haar

theorem flux_disk_poincare {R : ℝ} (hR : 0 < R) {f : Plane → ℝ} {L : ℝ≥0}
    (hl : LipschitzOnWith L f (ball 0 R)) :
    ∃ c : ℝ, (∫⁻ x in ball 0 R, E ((f x-c)^2) ∂μ) ≤
      E (16 * R^2) * ∫⁻ x in ball 0 R, E (‖D f x‖^2) ∂μ := by
  obtain ⟨v,hv,heq⟩ := hl.extend_real
  let B := ball (0:Plane) R
  let w := fun x => E (‖D v x‖^2)
  let C := E (R^2) * (4 * ∫⁻ x in B, w x ∂μ)
  let g := fun x z => E ((v x - v (fluxHalfMap z 1 x))^2)
  have hg : Measurable (Function.uncurry g) := by
    have hc : Continuous (fun p : Plane × Plane => fluxHalfMap p.2 1 p.1) :=
      continuous_fst.add (((continuous_snd.sub continuous_fst).const_smul (1/2:ℝ)).const_smul (1:ℝ))
    exact (((hv.continuous.comp continuous_fst).sub (hv.continuous.comp hc)).pow 2).measurable.ennreal_ofReal
  have hh (z) (hz : z ∈ B) : (∫⁻ x in B, g x z ∂μ) ≤ C := by
    obtain ⟨hd,hint⟩ := flux_half_slices hz hv
    refine le_trans ?_ (mul_le_mul_right hint (E (R^2)))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hd,ae_restrict_mem (show MeasurableSet B from measurableSet_ball)] with x hx h
    exact flux_half_segment h hz hv.lipschitzOnWith hx
  obtain ⟨z,hz,hz'⟩ := flux_half_average hR hg hh
  have hmid (x) : fluxHalfMap z 1 x = fluxHalfMap x 1 z := by
    unfold fluxHalfMap
    module
  have hbound (x) : E ((v x - v z)^2) ≤ 2 * g x z + 2 * g z x := by
    unfold g
    rw [← hmid x]
    have h : (v x - v z)^2 ≤ 2 * (v x - v (fluxHalfMap z 1 x))^2 +
        2 * (v z - v (fluxHalfMap z 1 x))^2 := by
      nlinarith only [sq_nonneg (v x + v z - 2 * v (fluxHalfMap z 1 x))]
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  have hsum : (∫⁻ x in B, E ((v x - v z)^2) ∂μ) ≤ 2 * C + 2 * C := by
    have hm : Measurable (fun x => g x z) := hg.comp (measurable_id.prodMk measurable_const)
    refine (lintegral_mono hbound).trans ?_
    have hmm : Measurable (fun x => 2 * g x z) := measurable_const.mul hm
    rw [lintegral_add_left hmm,lintegral_const_mul _ hm,
      lintegral_const_mul' _ _ (by norm_num)]
    exact add_le_add (mul_le_mul_right (hh z hz) _) (mul_le_mul_right hz' _)
  refine ⟨v z,?_⟩
  have hder : (∫⁻ x in B, E (‖D f x‖^2) ∂μ) = ∫⁻ x in B, w x ∂μ := by
    refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have he : f =ᶠ[𝓝 x] v := (isOpen_ball.eventually_mem hx).mono fun _ hy => heq hy
    exact congrArg (fun T => E (‖T‖^2)) he.fderiv_eq
  rw [hder]
  refine le_trans (setLIntegral_congr_fun measurableSet_ball
    (show EqOn (fun x => E ((f x - v z)^2)) (fun x => E ((v x - v z)^2)) B from
      fun x hx => congrArg (fun a => E ((a - v z)^2)) (heq hx))).le (hsum.trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),ENNReal.ofReal_ofNat]
  unfold C
  ring

end RemovableSingularityLean.IntrinsicFlux
