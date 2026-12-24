/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergyCutoff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Localization of a planar first-order system

§2. Cut off both components of a field at once.
The elliptic contraction and curl of its derivative stay bounded.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Localize a field of size O(s) on a double disk with only bounded
errors in the contraction and curl. -/
theorem graphbound_localize {K : ℝ} (hK : 0 < K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : Plane) (s : ℝ), 0 < s →
    ∀ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (G : Fin 2 → Plane → ℝ),
      (∀ y ∈ ball x (2*s), ∀ j, ContDiffAt ℝ 1 (G j) y) →
      (∀ y ∈ ball x (2*s), ∀ j, |G j y| ≤ K*s) →
      (∀ y ∈ ball x (2*s), ∀ i j, |A y i j| ≤ K) →
      (∀ y ∈ ball x (2*s), |∑ i, ∑ j, A y i j * fderiv ℝ (G j) y (e i)| ≤ K) →
      (∀ y ∈ ball x (2*s), |fderiv ℝ (G 0) y (e 1) - fderiv ℝ (G 1) y (e 0)| ≤ K) →
      ∃ F : Fin 2 → Plane → ℝ,
        (∀ j, ContDiff ℝ 1 (F j)) ∧ (∀ j, tsupport (F j) ⊆ ball x (2*s)) ∧
        (∀ y ∈ ball x s, ∀ j, fderiv ℝ (F j) y = fderiv ℝ (G j) y) ∧
        (∀ y ∈ ball x (2*s), |∑ i, ∑ j, A y i j * fderiv ℝ (F j) y (e i)| ≤ B) ∧
        (∀ y ∈ ball x (2*s), |fderiv ℝ (F 0) y (e 1) - fderiv ℝ (F 1) y (e 0)| ≤ B) := by
  obtain ⟨L, hL, hη⟩ := graphbound_cutoff
  refine ⟨K + 4 * (K * (K*L)) + 2 * (K*L), by positivity, ?_⟩
  intro x s hs A G hG hsize ha htr hsk
  obtain ⟨η, hc, hsup, h1, hb, _, hd⟩ := hη x s hs
  let F := fun j y => η y * G j y
  have he (y) (hy : y ∈ ball x (2*s)) (i j : Fin 2) :
      fderiv ℝ (F j) y (e i) =
        η y * fderiv ℝ (G j) y (e i) + G j y * fderiv ℝ η y (e i) := by
    unfold F
    rw [fderiv_fun_mul (hc.differentiable one_ne_zero y)
      ((hG y hy j).differentiableAt one_ne_zero)]
    simp
  have hE (y) (hy : y ∈ ball x (2*s)) (i j : Fin 2) :
      |G j y * fderiv ℝ η y (e i)| ≤ K*L := by
    rw [abs_mul]
    have hi := (fderiv ℝ η y).le_of_opNorm_le (hd y) (e i)
    rw [Real.norm_eq_abs, (e).orthonormal.1 i, mul_one] at hi
    have := mul_le_mul (hsize y hy j) hi (abs_nonneg _) (by positivity)
    exact this.trans_eq (by field_simp)
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases h : y ∈ tsupport η
    · exact hc.contDiffAt.mul (hG _ (hsup h) _)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      simp only [F, hz, Pi.zero_apply, zero_mul]
  · intro j
    apply Subset.trans _ hsup
    exact tsupport_mul_subset_left
  · intro y hy j
    apply EventuallyEq.fderiv_eq
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    simp only [F, h1 z hz, one_mul]
  · intro y hy
    let E := fun i j => A y i j * (G j y * fderiv ℝ η y (e i))
    have hE' (i j) : |E i j| ≤ K * (K*L) := by
      unfold E
      rw [abs_mul]
      exact mul_le_mul (ha y hy i j) (hE y hy i j) (abs_nonneg _) hK.le
    have hid : (∑ i, ∑ j, A y i j * fderiv ℝ (F j) y (e i)) =
        η y * (∑ i, ∑ j, A y i j * fderiv ℝ (G j) y (e i)) + ∑ i, ∑ j, E i j := by
      simp only [he y hy, Finset.mul_sum, ← Finset.sum_add_distrib, E]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_ |>.trans
      (le_add_of_nonneg_right (by positivity)))
    · rw [abs_mul]
      exact (mul_le_mul (hb y) (htr y hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul K)
    · simp only [Fin.sum_univ_two]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
      linarith only [hE' 0 0, hE' 0 1, hE' 1 0, hE' 1 1]
  · intro y hy
    rw [he y hy, he y hy, add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul (hb y) (hsk y hy) (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))
    · exact (abs_sub _ _).trans ((add_le_add (hE y hy 1 0) (hE y hy 0 1)).trans_eq
        (two_mul _).symm)

end RemovableSingularityLean.LocalGeometry
