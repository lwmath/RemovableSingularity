/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRevPowers
public import RemovableSingularityLean.OneSidedCurvature.TubeRay
import RemovableSingularityLean.OneSidedCurvature.WeightTiltDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic sum of the low-height energies

§4. Sum the squared defect and the normalized tilt with
the two exponents p+η and p+η+2. The same constant works throughout
the permitted range of η.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

private theorem tube_rev_two {q t : ℝ} (ht : 0 < t) :
    t ^ (-(q + 2)) = t ^ (-q) / t ^ 2 := by
  rw [neg_add,← sub_eq_add_neg,Real.rpow_sub ht,Real.rpow_two]

theorem tube_rev_sum {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a η : ℝ} {H f D : E3 → ℝ} {x : E3},
      0 < a → η ∈ Ioo (0 : ℝ) 1 → 0 < H x → 0 ≤ f x → ∀ N : ℕ,
      let t := fun j : ℕ => a / 2 ^ j
      (∑ j ∈ Finset.range N, E (t j ^ (-(p + η))) * tubeRayEnergy H f D (t j) η x) ≤
        E C * E (H x ^ (-p) * (f x / H x) ^ (2 + η) + H x ^ (-(p + η)) * D x ^ 2) := by
  obtain ⟨C,hC,hbound⟩ := tube_rev_powers hp
  refine ⟨C,hC,?_⟩
  intro a η H f D x ha hη hH hf N t
  let q := p + η
  let v := fun (s : ℝ) (j : ℕ) => if H x < 4 * t j then t j ^ (-s) else 0
  have ht (j) : 0 < t j := div_pos ha (by positivity)
  have hnon (s j) : 0 ≤ v s j := by
    have := ht j
    unfold v
    split <;> positivity
  have hb (s) (hs : s ∈ Icc p (p + 3)) :
      ∑ j ∈ Finset.range N, v s j ≤ C * H x ^ (-s) := hbound hs ha hH N
  let u := fun j => v (q + 2) j * f x ^ (2 + η) + v q j * D x ^ 2
  have hu (j) (_ : j ∈ Finset.range N) : 0 ≤ u j :=
    add_nonneg (mul_nonneg (hnon _ _) (Real.rpow_nonneg hf _))
      (mul_nonneg (hnon _ _) (sq_nonneg _))
  have he (j) (_ : j ∈ Finset.range N) :
      E (t j ^ (-(p + η))) * tubeRayEnergy H f D (t j) η x = E (u j) := by
    unfold u v tubeRayEnergy
    by_cases h : H x < 4 * t j
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (ht j).le _),tube_rev_two (ht j)]
      unfold q
      congr 1
      ring
    simp only [ite_eq_right h,zero_mul,zero_add,mul_zero,ENNReal.ofReal_zero]
  rw [Finset.sum_congr rfl he,← ENNReal.ofReal_sum_of_nonneg hu,← ENNReal.ofReal_mul hC.le,
    weight_tilt_density hH hf,sub_eq_add_neg,← neg_add]
  apply ENNReal.ofReal_le_ofReal
  unfold u
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,mul_add,← mul_assoc,← mul_assoc]
  have hq : q ∈ Icc p (p + 3) := by unfold q; constructor <;> linarith only [hη.1,hη.2]
  have hq' : q + 2 ∈ Icc p (p + 3) := by unfold q; constructor <;> linarith only [hη.1,hη.2]
  exact add_le_add (mul_le_mul_of_nonneg_right (hb _ hq') (Real.rpow_nonneg hf _))
    (mul_le_mul_of_nonneg_right (hb _ hq) (sq_nonneg _))


end RemovableSingularityLean.OneSidedCurvature
