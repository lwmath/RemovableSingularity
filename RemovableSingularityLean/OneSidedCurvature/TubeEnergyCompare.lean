/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeTiltCross
import Mathlib.Tactic.Ring

/-!
# Cancellation in the comparison with stability

§4. Compare the stability test ζ f with the three
affine tests ζ² vᵢ. The potential and the two mixed gradient terms
cancel. This calculation takes place pointwise, including at zero tilt.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_energy_compare {P : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hs : ∀ u v, P u v = P v u)
    {f : ℝ} {a : E3} {v : Fin 3 → ℝ} {X : Fin 3 → E3}
    (hv : (∑ i, v i ^ 2) = f ^ 2) (hx : (∑ i, v i • X i) = f • a)
    (q z : ℝ) (G : E3) (R : Fin 3 → E3 →L[ℝ] ℝ) (g : Fin 3 → ℝ) :
    let T := fun i => z ^ 2 • X i + (2 * z * v i) • G
    let J := fun i => P (X i) (T i) - q * v i * (z ^ 2 * v i) - R i (T i) + g i * (z ^ 2 * v i)
    P (z • a + f • G) (z • a + f • G) - q * (z * f) ^ 2 - (∑ i, J i) =
      f ^ 2 * P G G - z ^ 2 * ((∑ i, P (X i) (X i)) - P a a) +
        ∑ i, (R i (T i) - g i * (z ^ 2 * v i)) := by
  intro T J
  have he (i) : J i =
      z ^ 2 * P (X i) (X i) + (2*z) * (v i * P G (X i)) - (q*z^2) * v i ^ 2 -
      (R i (T i) - g i * (z ^ 2 * v i)) := by
    unfold J
    rw [show P (X i) (T i) = z ^ 2 * P (X i) (X i) + 2 * z * v i * P (X i) G by
      simp only [T,map_add,map_smul,smul_eq_mul],hs G (X i)]
    ring
  have hcross : ∑ i, v i * P G (X i) = f * P G a := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (P G) hx
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hcross,hv]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hs a G]
  ring

end RemovableSingularityLean.OneSidedCurvature
