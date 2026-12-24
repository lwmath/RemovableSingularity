/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassCutGradient
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Energy of an ambient annular cutoff

§4 and §6. The ambient derivative bounds the surface
gradient. Outside the open window the function and its derivative
vanish, so only the surface area in that window enters the estimate.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem mass_annulus_energy {S U W : Set E3} {R L q : ℝ} {w : E3 → ℝ}
    (hs : embedded_surface S) (ho : IsOpen W) (hr : 0 < R) (hr' : R ≤ 1) (hL : 0 ≤ L)
    (hq : 0 < q) (hc : ContDiff ℝ 1 w) (ht : tsupport w ⊆ W)
    (hw : ∀ x, w x ∈ Icc (0 : ℝ) 1) (hd : ∀ x, ‖fderiv ℝ w x‖ ≤ L/R) :
    (∫⁻ x in S ∩ U, E (‖gapBaseGradient S w x‖ ^ q + w x ^ q) ∂μ) ≤
      E ((L ^ q + 1) / R ^ q) * μ (S ∩ W) := by
  let C := E ((L ^ q + 1) / R ^ q)
  refine (lintegral_mono_set inter_subset_left).trans ?_
  have he : (∫⁻ x in S, W.indicator (fun _ => C) x ∂μ) = C * μ (S ∩ W) := by
    rw [lintegral_indicator_const ho.measurableSet, Measure.restrict_apply ho.measurableSet,
      inter_comm]
  refine le_trans (setLIntegral_mono' (measurableSet_gap_surface hs) ?_) he.le
  intro x hx
  have hg := mass_cut_gradient hs hx (hc.differentiable one_ne_zero x)
  by_cases hxW : x ∈ W
  · rw [indicator_of_mem hxW]
    apply ENNReal.ofReal_le_ofReal
    rw [add_div, ← Real.div_rpow hL hr.le]
    refine add_le_add (Real.rpow_le_rpow (norm_nonneg _) (hg.trans (hd x)) hq.le) ?_
    refine (Real.rpow_le_one (hw x).1 (hw x).2 hq.le).trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hr q), one_mul]
    exact Real.rpow_le_one hr.le hr' hq.le
  have hz : x ∉ tsupport w := fun h => hxW (ht h)
  rw [fderiv_of_notMem_tsupport ℝ hz, norm_zero] at hg
  rw [le_antisymm hg (norm_nonneg _), image_eq_zero_of_notMem_tsupport hz,
    Real.zero_rpow hq.ne', zero_add, ENNReal.ofReal_zero]
  exact zero_le

end RemovableSingularityLean.OneSidedCurvature
