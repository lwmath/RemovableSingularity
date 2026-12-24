/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Averaging a first derivative along the segment between jets

§2. Use the operator norm of the entire covector, which
simultaneously controls the height and slope coefficients.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At fixed base point and fixed lower Hessian, the scalar residual
has only height and slope as arguments. -/
@[expose] noncomputable def dtAverage (f : E → ℝ) (p q : E) : E →L[ℝ] ℝ :=
  ∫ s in (0 : ℝ)..1, D f (p + s • (q - p))

theorem dt_average {f : E → ℝ} {p q : E} {C : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (p + s • (q - p)) ∧
      ‖D f (p + s • (q - p))‖ ≤ C) :
    f q - f p = dtAverage f p q (q - p) ∧ ‖dtAverage f p q‖ ≤ C := by
  let g := fun s : ℝ => p + s • (q - p)
  have hc : ContinuousOn (fun s => D f (g s)) (Icc 0 1) := by
    intro s hs
    exact (((h s hs).1.continuousAt_fderiv one_ne_zero).comp (f := g)
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const))).continuousWithinAt
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => f (g t)) (D f (g s) (q - p)) s := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hg : HasDerivAt g (q - p) s := by
      simpa only [one_smul, id_eq, g] using ((hasDerivAt_id s).smul_const (q - p)).const_add p
    exact ((h s hs).1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hg
  constructor
  · rw [dtAverage, ContinuousLinearMap.intervalIntegral_apply
      (hc.intervalIntegrable_of_Icc zero_le_one) (q - p),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hc.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one)]
    simp [g]
  · have hb : ∀ t ∈ uIoc (0 : ℝ) 1, ‖D f (g t)‖ ≤ C := by
      rw [uIoc_of_le zero_le_one]
      exact fun t ht => (h t (Ioc_subset_Icc_self ht)).2
    simpa only [dtAverage, g, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb

end RemovableSingularityLean.LocalGeometry
