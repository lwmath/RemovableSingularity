/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBaseLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing of the first normalization error

§6. The two losses vanish for every fixed positive first
scale and smoothing parameter. The resulting multiplicative error
in the bound for the normalizer tends to one.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

@[expose] noncomputable def bandBaseError (K ε δ M : ℝ) : ℝ :=
  K * exp (-ε * M / 5) + bandCutoff (δ*M)^2 * K

theorem band_base_error {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (K : ℝ) :
    Tendsto (bandBaseError K ε δ) atTop (𝓝 0) ∧
    Tendsto (fun M => (1 - bandBaseError K ε δ M)⁻¹) atTop (𝓝 1) := by
  have hv (u : ℝ) (hu : 0 < u) : Tendsto (fun M => exp (-(u * M))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop hu)
  have hl : Tendsto (fun M => exp (-ε * M / 5)) atTop (𝓝 0) := by
    refine (hv (ε/5) (by positivity)).congr ?_
    intro M
    congr 1
    ring
  have hr : Tendsto (fun M => bandCutoff (δ*M)) atTop (𝓝 0) := by
    refine (hv (1/1000*δ) (by positivity)).congr ?_
    intro M
    unfold bandCutoff
    congr 1
    ring
  have hh : Tendsto (bandBaseError K ε δ) atTop (𝓝 0) := by
    unfold bandBaseError
    simpa using (hl.const_mul K).add ((hr.pow 2).mul_const K)
  refine ⟨hh,?_⟩
  simpa using (hh.const_sub 1).inv₀ (by norm_num)

end RemovableSingularityLean.Weights
