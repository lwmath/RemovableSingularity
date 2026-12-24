/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthRadialTrace
public import RemovableSingularityLean.RemovalCriteria.GrowthRadialTest
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pointwise radial estimate with the cutoff derivative

§3. Keep the mixed term to avoid paying for a power of
the reciprocal exponent in the passage to small exponents.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

theorem growth_radial_point {x n : E3} {s κ : ℝ} {f : Fin 2 → E3} {A : E3 →L[ℝ] E3}
    {ζ : E3 → ℝ} (hx : x ≠ 0) (hs : s ≤ 1) (hf : Orthonormal ℝ f)
    (hκ : κ ^ 2 = ∑ i, ‖A (f i)‖ ^ 2) (hζ : ContDiff ℝ 1 ζ) :
    let u := fun y => ‖y‖ ^ (s - 2) * ζ y ^ 2
    s * u x ≤ (⟪x,svProj n (gradient u x)⟫ +
      u x * (2 - (∑ i, ⟪f i,A (f i)⟫) * ⟪x,n⟫)) +
      ‖x‖ ^ s * κ ^ 2 * ζ x ^ 2 +
      2 * ‖x‖ ^ (s - 1) * |ζ x| * ‖svProj n (gradient ζ x)‖ := by
  intro u
  have hr := norm_pos_iff.mpr hx
  have h₂ : ‖x‖ ^ s = ‖x‖ ^ (s - 2) * ‖x‖ ^ 2 := by
    rw [← Real.rpow_two,← Real.rpow_add hr,sub_add_cancel]
  have h₁ : ‖x‖ ^ (s - 1) = ‖x‖ ^ (s - 2) * ‖x‖ := by
    rw [show s - 1 = s - 2 + 1 by ring,Real.rpow_add hr,Real.rpow_one]
  have htrace := mul_le_mul_of_nonneg_right (growth_radial_trace (n := n) hx hs hf hκ)
    (show 0 ≤ ‖x‖ ^ (s - 2) * ζ x ^ 2 by positivity)
  have he : -(ζ x * ⟪x,svProj n (gradient ζ x)⟫) ≤
      |ζ x| * (‖x‖ * ‖svProj n (gradient ζ x)‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have hmix := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * ‖x‖ ^ (s - 2) by positivity)
  unfold u
  rw [growth_radial_test hx hζ,map_smul,map_add,map_smul,map_smul,real_inner_smul_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,h₂,h₁]
  rw [div_eq_mul_inv] at htrace ⊢
  linarith only [htrace,hmix]

end RemovableSingularityLean.RemovalCriteria
