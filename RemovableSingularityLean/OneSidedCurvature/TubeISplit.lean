/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherAbsorb
public import RemovableSingularityLean.OneSidedCurvature.TubeWeightEnergy
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Positivity

/-!
# Integrating the direct estimate on a window

§4. Separate the three terms with continuous densities
from the curvature term. No finiteness of the outer mass is needed.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}
open scoped ENNReal
local notation "E" => ENNReal.ofReal


theorem tube_i_split {Q T I P : E3 → ℝ} {a b c : ℝ} (hm : MeasurableSet M)
    (ht : ContinuousOn T M) (hi : ContinuousOn I M) (hp : ContinuousOn P M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∫⁻ y in M, E (a * (Q y + T y) + b * I y + c * P y) ∂μ) ≤
      E a * ((∫⁻ y in M, E (Q y) ∂μ) + (∫⁻ y in M, E (T y) ∂μ)) +
      E b * (∫⁻ y in M, E (I y) ∂μ) + E c * (∫⁻ y in M, E (P y) ∂μ) := by
  rw [← lintegral_add_right' _ (ht.aemeasurable hm).ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _ (show AEMeasurable (fun x => E b * E (I x)) ((μ).restrict M)
      from aemeasurable_const.mul (hi.aemeasurable hm).ennreal_ofReal),
    ← lintegral_add_right' _ (show AEMeasurable (fun x => E c * E (P x)) ((μ).restrict M)
      from aemeasurable_const.mul (hp.aemeasurable hm).ennreal_ofReal)]
  refine lintegral_mono fun x => ?_
  dsimp only
  rw [← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_add_le.trans (add_le_add
    (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)) le_rfl)
  rw [ENNReal.ofReal_mul ha]
  exact mul_le_mul_right ENNReal.ofReal_add_le _

theorem tube_i_cont {H f : E3 → ℝ} {η : ℝ} (hη : 0 < η) (p : ℝ)
    (hH : ∀ y ∈ S, 0 < H y) (hh : ContinuousOn H S) (hf : ContinuousOn f S) :
    ContinuousOn (fun y => H y ^ (-p) * (f y / H y) ^ (2 + η)) S ∧
    ContinuousOn (fun y => H y ^ (-(p + η) - 2) * f y ^ 4) S ∧
    ContinuousOn (fun y => H y ^ (-p)) S := by
  have hn := fun y hy => (hH y hy).ne'
  have hc := hh.rpow_const (p := -p) (fun y hy => Or.inl (hn y hy))
  exact ⟨hc.mul ((hf.div hh hn).rpow_const (fun _ _ => Or.inr (by positivity))),
    (hh.rpow_const (fun y hy => Or.inl (hn y hy))).mul (hf.pow 4),hc⟩


end RemovableSingularityLean.OneSidedCurvature
