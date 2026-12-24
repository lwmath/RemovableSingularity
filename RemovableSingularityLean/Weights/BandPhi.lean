/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMass
public import RemovableSingularityLean.OrderedLine.ApplyMass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The cumulative update is independent of the normal

§6. The sign change acts by reflection of the
asymmetry parameter, preserving its probability measure.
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


open OrderedLine MeasureTheory

@[expose] noncomputable def bandPhi (S : Set E3) (W : E3 → ℝ) (k : ℝ → ℝ)
    (θ L J : ℝ) (x n : E3) : ℝ :=
  let T := bandLength L
  L + θ * log T + θ * ∫ u : Bias, ∫ t in Ioc 0 T,
    (cumulative (scaledKernel k L J)
      (-log (bandSigma S W x n T u t * t ^ θ)) - 1) / t ∂volume ∂biasMeasure

private theorem band_reflect_integral (F : ℝ → ℝ) :
    (∫ u : Bias, F (1 - (u : ℝ)) ∂biasMeasure) =
      ∫ u : Bias, F u ∂biasMeasure := by
  rw [biasMeasure,integral_smul_measure,integral_smul_measure,
    integral_subtype_comap measurableSet_Icc (fun z => F (1 - z)),
    integral_subtype_comap measurableSet_Icc F,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1/4:ℝ) ≤ 3/4),
    ← intervalIntegral.integral_of_le (by norm_num : (1/4:ℝ) ≤ 3/4),
    intervalIntegral.integral_comp_sub_left]
  norm_num

theorem band_phi_neg {S : Set E3} {x n : E3} {L : ℝ}
    (h : (bandAtoms S x n (bandLength L)).Finite)
    (W : E3 → ℝ) (k : ℝ → ℝ) (θ J : ℝ) :
    bandPhi S W k θ L J x (-n) = bandPhi S W k θ L J x n := by
  unfold bandPhi
  simp_rw [band_sigma_neg h]
  exact congrArg (fun z => L + θ * log (bandLength L) + θ * z)
    (band_reflect_integral fun u => ∫ t in Ioc 0 (bandLength L),
      (cumulative (scaledKernel k L J)
        (-log (bandSigma S W x n (bandLength L) u t * t ^ θ)) - 1) / t)

end RemovableSingularityLean.Weights
