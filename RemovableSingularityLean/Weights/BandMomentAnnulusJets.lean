/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherPatchStability
import RemovableSingularityLean.LocalGeometry.ChartScaleBounds
import Mathlib.Tactic.NormNum

/-!
# Uniform coefficients for stability on all dilated annuli

§7. Contracting just the position
variable does not increase either joint derivative norm.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

local notation "U" => ball (0 : E3) 1

theorem band_moment_annulus_jets {F : E3 → E3 → ℝ} {l : ℝ}
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ J : ℝ, 0 < J ∧ ∀ R ∈ Ioc (0:ℝ) 1,
    let G := fun y : E3 => F ((0:E3) + R • y)
    let W := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ G y n) ∧
    (∀ y ∈ U, ∀ (z : E3) (t : ℝ), G y (t • z) = |t| * G y z) ∧
    (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z)) ∧
    (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) n w w) ∧
    ∀ y ∈ W, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry G)) (y,n)‖ ≤ J ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry G) (y,n)‖ ≤ J := by
  obtain ⟨J,hJ,hbound⟩ := higher_stability_bounds hf
  refine ⟨J,hJ,?_⟩
  intro R hR G W
  have hm (y : E3) : ‖(0:E3) + R • y‖ ≤ ‖y‖ := by
    rw [zero_add,norm_smul,Real.norm_of_nonneg hR.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hR.2
  have hu (y : E3) (hy : y ∈ U) : (0:E3) + R • y ∈ U :=
    mem_ball_zero_iff.mpr ((hm y).trans_lt (mem_ball_zero_iff.mp hy))
  refine ⟨fun y hy => hb _ (hu y hy),fun y hy => hh _ (hu y hy),
    fun y hy z hz => contDiffAt_chartScale (p := (y,z)) (x₀ := 0) (t := R)
      (hf _ (hu y hy) z hz),fun y hy => hell _ (hu y hy),?_⟩
  intro y hy n hn
  have hK : (0:E3) + R • y ∈ closedBall (0:E3) (1/2) :=
    mem_closedBall_zero_iff.mpr ((hm y).trans (hy.2.trans (by norm_num)).le)
  have hc := hf _ (closedBall_subset_ball (by norm_num : (1/2:ℝ) < 1) hK)
    n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hd (j : ℕ) (hj : j ≤ 3) :=
    norm_iteratedFDeriv_chartScale_le (x₀ := 0) (p := (y,n)) (t := R) ⟨hR.1.le,hR.2⟩ hc hj
  have h₂ := hd 2 (by decide)
  simp only [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at h₂
  exact ⟨h₂.trans (hbound _ hK n hn).1,(hd 3 le_rfl).trans (hbound _ hK n hn).2⟩

end RemovableSingularityLean.Weights
