/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightMatch
public import RemovableSingularityLean.Weights.BandHit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Logarithmic height from the graph derivative

§6. The bound linear in central
height cancels the logarithmic denominator. Scaling by the
relative curvature radius then cancels the chart radius.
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

open InnerProductSpace
local notation "Form" => E3 →L[ℝ] ℝ

open NormedSpace
variable {S : Set E3} {p n : E3 → E3} {x e : E3} {b t ε : ℝ} {a : ℝ → E3 → ℝ} {y L : ℝ}

theorem band_log_height {H : Plane → ℝ} {q : E3 → Plane}
    (hr : 0 < ‖x‖) (hb : 0 < b) (hb' : b = cappedRadius S (‖x‖ / 100) x / 16384)
    (hL : 0 < L) (hp : 0 < H 0) (hc : DifferentiableAt ℝ H 0)
    (hd : ‖fderiv ℝ H 0‖ ≤ L * H 0)
    (hq : q x = 0) (hq' : DifferentiableAt ℝ q x) (hqd : ‖fderiv ℝ q x‖ ≤ b⁻¹)
    (he : ∀ᶠ z in 𝓝 x, |a y z| * ‖p z‖ = b * H (q z)) :
    relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ 16384 * L := by
  have hc' : HasFDerivAt H (fderiv ℝ H 0) (q x) := by rw [hq]; exact hc.hasFDerivAt
  have hpos : 0 < b * H (q x) := by rw [hq]; exact mul_pos hb hp
  have hD := ((hc'.comp x hq'.hasFDerivAt).const_smul b).log hpos.ne'
  have heq : bandHeightForm p a x y =
      (b * H (q x))⁻¹ • b • (fderiv ℝ H 0).comp (fderiv ℝ q x) :=
    (hD.congr_of_eventuallyEq (f₁ := fun z => log (|a y z| * ‖p z‖))
      (he.mono fun _ h => congrArg log h)).fderiv
  have hu : ‖bandHeightForm p a x y‖ ≤ L * b⁻¹ := by
    rw [heq,hq,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hb.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hd hqd (norm_nonneg _) (by positivity))) hb.le)
      (by positivity : 0 ≤ (b * H 0)⁻¹)).trans_eq ?_
    field_simp
  have hr' : ‖bandRaise x (bandHeightForm p a x y)‖ =
      ‖x‖ * ‖bandHeightForm p a x y‖ := by
    change ‖‖x‖ • (toDual ℝ E3).symm (bandHeightForm p a x y)‖ = _
    rw [norm_smul,Real.norm_of_nonneg hr.le,LinearIsometryEquiv.norm_map]
  have hcap : cappedRadius S (‖x‖ / 100) x = 16384 * b := by rw [hb',mul_div_cancel₀ _ (by norm_num)]
  rw [hr',relativeCurvatureRadius,hcap]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hr.le)
    (by positivity : 0 ≤ 16384 * b / ‖x‖)).trans_eq ?_
  field_simp

end RemovableSingularityLean.Weights
