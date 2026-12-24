/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergyCutoff
public import RemovableSingularityLean.LocalGeometry.GBCoarsePairing
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elliptic contraction and skew part of the affine slopes

§2. Individual slopes may be large. Test the frozen
operator and the curl on the same small residual to control the two
combinations of slopes needed by the first-order energy inequality.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

theorem graphbound_slopes {K M P : ℝ} (hK : 0 < K) (hM : 0 ≤ M) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Plane) (s : ℝ), 0 < s →
    ∀ (A Q : Mat) (v : Plane → ℝ) (F : Fin 2 → Plane → ℝ),
      (∀ y ∈ ball x (4*s), ContDiffAt ℝ 2 v y) →
      (∀ i j, |A i j| ≤ K) →
      (∀ y ∈ ball x (4*s), ∀ j, ContDiffAt ℝ 1 (F j) y) →
      (∀ y ∈ ball x (2*s), ∀ j, |F j y| ≤ M*s) →
      (∀ y ∈ ball x (4*s), ∀ i j, fderiv ℝ (F j) y (e i) =
        fderiv ℝ (fderiv ℝ v) y (e i) (e j) - Q i j) →
      (∫ y in ball x (2*s), |∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ v) y (e i) (e j)|) ≤ P*s^2 →
      |∑ i, ∑ j, A i j * Q i j| ≤ C ∧ |Q 1 0 - Q 0 1| ≤ C := by
  obtain ⟨L, hL, hcut⟩ := graphbound_cutoff
  let W := K + 1
  let C := (P + 4*W*(4*Real.pi*L*M))/Real.pi
  refine ⟨C, by unfold C W; positivity, ?_⟩
  intro x s hs A Q v F hv ha hc hb hq hp
  obtain ⟨η, hη, hsup, h1, hbη, hn, hd⟩ := hcut x s hs
  have hsub : ball x (2*s) ⊆ ball x (4*s) := ball_subset_ball (by linarith)
  have htest (B : Mat) (hB : ∀ i j, |B i j| ≤ W)
      (ht : (∫ y in ball x (2*s),
        |∑ i, ∑ j, B i j * fderiv ℝ (fderiv ℝ v) y (e i) (e j)|) ≤ P*s^2) :
      |∑ i, ∑ j, B i j * Q i j| ≤ C := by
    refine graphbound_pairing (P := P) hs hL hM (by unfold W; positivity)
      hη hsup h1 hbη hn hd hc hb hB (le_trans (le_of_eq ?_) ht)
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    simp only [hq y (hsub hy), mul_sub, Finset.sum_sub_distrib, sub_add_cancel]
  refine ⟨htest A (fun i j => (ha i j).trans (le_add_of_nonneg_right zero_le_one)) hp, ?_⟩
  let B : Mat := !![0, -1; 1, 0]
  have hB (i j) : |B i j| ≤ W := by
    fin_cases i <;> fin_cases j <;> norm_num [B, W] <;> linarith
  have ht : (∫ y in ball x (2*s),
      |∑ i, ∑ j, B i j * fderiv ℝ (fderiv ℝ v) y (e i) (e j)|) ≤ P*s^2 := by
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_ball
      (g := fun _ => (0 : ℝ)) ?_)) (by simp; positivity)
    intro y hy
    simp [Fin.sum_univ_two, B, -EuclideanSpace.basisFun_apply,
      (hv y (hsub hy)).isSymmSndFDerivAt (by norm_num) (e 1) (e 0)]
  simpa [B, Fin.sum_univ_two, sub_eq_neg_add] using htest B hB ht

/-- Lipschitz variation of the coefficients can be paired with the
slope bound at scale s. -/
theorem graphbound_vary_slopes {s K C : ℝ} (hK : 0 < K)
    {A B Q : Mat} (h : ∀ i j, |A i j - B i j| ≤ K * (2*s))
    (hq : ∀ i j, |Q i j| * (2*s) ≤ K) (ha : |∑ i, ∑ j, A i j * Q i j| ≤ C) :
    |∑ i, ∑ j, B i j * Q i j| ≤ C + 4*K*K := by
  have hb (i j) : |(A i j - B i j) * Q i j| ≤ K*K := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm (2*s)]
    exact mul_le_mul_of_nonneg_left (hq i j) hK.le
  have ht : |∑ i, ∑ j, (A i j - B i j) * Q i j| ≤ 4*K*K := by
    simp only [Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    linarith only [hb 0 0, hb 0 1, hb 1 0, hb 1 1]
  simp only [sub_mul, Finset.sum_sub_distrib] at ht
  have he := (abs_sub _ _).trans (add_le_add ha ht)
  rwa [sub_sub_cancel] at he

end RemovableSingularityLean.LocalGeometry
