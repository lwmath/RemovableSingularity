/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthStablePoint
public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A compactly supported test for stability

§3. The original cutoff vanishes near the puncture.
Differentiate the weighted cutoff in the tangent plane of the surface.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

open OneSidedCurvature

theorem growth_stable_test {S : Set E3} {ζ : E3 → ℝ} (hS : embedded_surface S)
    (hζ : ContDiff ℝ 1 ζ) (h₀ : (0 : E3) ∉ tsupport ζ) (s : ℝ) :
    let v := fun x => ‖x‖ ^ (s / 2) * ζ x
    ContDiff ℝ 1 v ∧ tsupport v ⊆ tsupport ζ ∧
    ∀ x ∈ S, x ≠ 0 →
      v x ^ 2 = ‖x‖ ^ s * ζ x ^ 2 ∧
      ‖gapBaseGradient S v x‖ ^ 2 ≤ s ^ 2 / 2 * (‖x‖ ^ (s - 2) * ζ x ^ 2) +
        2 * (‖x‖ ^ s * ‖gapBaseGradient S ζ x‖ ^ 2) := by
  intro v
  have hv : ContDiff ℝ 1 v := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds h₀] with y hy
      simp [v,image_eq_zero_of_notMem_tsupport hy]
    exact ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).mul hζ.contDiffAt
  refine ⟨hv,closure_mono (fun x hx h => hx (by simp [v,h])),?_⟩
  intro x hx hx₀
  constructor
  · unfold v
    rw [mul_pow,sq (‖x‖ ^ (s / 2)),← Real.rpow_add (norm_pos_iff.mpr hx₀),add_halves]
  obtain ⟨f,hf⟩ := hS x hx
  have hn := (gap_local_normal_eventually hf).self_of_nhds.2.1
  rw [higher_gradient_local hS hx hf (hv.differentiable one_ne_zero x),
    higher_gradient_local hS hx hf (hζ.differentiable one_ne_zero x)]
  exact growth_stable_point hx₀ hn hζ s

end RemovableSingularityLean.RemovalCriteria
