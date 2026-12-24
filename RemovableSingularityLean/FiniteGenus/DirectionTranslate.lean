/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Translating a direction disk at an interior point

§3. Subtract the boundary height and translate the
base coordinates. The original spatial argument of the integrand is
unchanged. The resulting equation on a fixed disk has the bounds
needed for the interior Hessian estimate.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Metric RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Every center in the half disk admits the same translated equation
and estimates on the disk of radius 1/16. -/
theorem direction_translate {F : E3 → E3 → ℝ} {n : E3}
    {i : Plane →ₗᵢ[ℝ] E3} {h t : ℝ} {u : Plane → ℝ} {b : Plane}
    (hn : ‖n‖ = 1) (hb : ‖b‖ < 1 / 2) (hh : 0 < h) (hh' : h < 1 / 8) (ht : |t| ≤ 1)
    (hu : ∀ y ∈ ball (0 : Plane) 1, |u y - t| ≤ 1 / 4 ∧ ContDiffAt ℝ 2 u y ∧
      ‖fderiv ℝ u y‖ ≤ 1 ∧ ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ 1 ∧
      (∑ j, ∑ k, comparisonA F h n i.toContinuousLinearMap y (u y) (gradient u y) j k *
        fderiv ℝ (fderiv ℝ u) y (e j) (e k)) =
          comparisonB F h n i.toContinuousLinearMap y (u y) (gradient u y)) :
    let q := h • (i b + t • n)
    let v := fun y => u (b + y) - t
    let g := fun y => i y + v y • n
    ‖q‖ < 1 / 4 ∧ (∀ y, fderiv ℝ (fderiv ℝ v) y = fderiv ℝ (fderiv ℝ u) (b + y)) ∧
    ∀ y ∈ ball 0 (1 / 16), ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧ ‖g y‖ ≤ 1 ∧
      (∀ c d : Plane, ‖c‖ = 1 → ‖d‖ = 1 → |fderiv ℝ (fderiv ℝ v) y c d| ≤ 54) ∧
      let N := n - i (gradient v y)
      let P := fderiv ℝ (fderiv ℝ (F (q + h • g y))) N
      (∑ a, ∑ b, P (i (e a)) (i (e b)) * fderiv ℝ (fderiv ℝ v) y (e a) (e b)) =
        h * mixedNormalTrace F (q + h • g y) N := by
  intro q v g
  have hd : fderiv ℝ v = fun y => fderiv ℝ u (b + y) := by
    funext y
    unfold v
    rw [fderiv_sub_const (f := fun z => u (b + z)), fderiv_comp_add_left (f := u)]
  have hH (y) : fderiv ℝ (fderiv ℝ v) y = fderiv ℝ (fderiv ℝ u) (b + y) := by
    rw [hd, fderiv_comp_add_left (f := fderiv ℝ u)]
  refine ⟨?_, hH, ?_⟩
  · have hq := norm_add_le (i b) (t • n)
    rw [i.norm_map, norm_smul, Real.norm_eq_abs, hn, mul_one] at hq
    unfold q
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    exact (mul_le_mul_of_nonneg_left (show ‖i b + t • n‖ ≤ 2 by linarith only [hq, hb, ht])
      hh.le).trans_lt (by linarith only [hh'])
  intro y hy
  have hy' := mem_ball_zero_iff.mp hy
  have hby : b + y ∈ ball (0 : Plane) 1 :=
    mem_ball_zero_iff.mpr ((norm_add_le b y).trans_lt (by linarith only [hb, hy']))
  obtain ⟨hval, hc, h₁, h₂, he⟩ := hu (b + y) hby
  refine ⟨(hc.comp (f := fun z => b + z) y (contDiffAt_const.add contDiffAt_id)).sub
    contDiffAt_const, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact h₁.trans (by norm_num)
  · have hnorm := norm_add_le (i y) (v y • n)
    rw [i.norm_map, norm_smul, Real.norm_eq_abs, hn, mul_one] at hnorm
    have hv : |v y| ≤ 1 / 4 := hval
    exact hnorm.trans (by linarith only [hy', hv])
  · intro c d hco hdo
    rw [hH, ← Real.norm_eq_abs]
    have hcd := (fderiv ℝ (fderiv ℝ u) (b + y) c).le_of_opNorm_le
      ((fderiv ℝ (fderiv ℝ u) (b + y)).le_of_opNorm_le h₂ c) d
    rw [hco, hdo, mul_one, mul_one] at hcd
    exact hcd.trans (by norm_num)
  · have hp : q + h • g y = h • (i (b + y) + u (b + y) • n) := by
      unfold q g v
      rw [← smul_add, add_add_add_comm, ← add_smul, add_sub_cancel, map_add]
    have hgrad : gradient v y = gradient u (b + y) := by
      unfold gradient
      rw [hd]
    simp only [hp, hgrad, hH]
    exact he

end RemovableSingularityLean.FiniteGenus
