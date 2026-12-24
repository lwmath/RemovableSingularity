/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBCoarseIBP
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing a frozen first-order system

§2. Pair the contraction of a vector field with a
cutoff to estimate its constant term. This uses only a first-moment
bound on the inhomogeneous term.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {x : Plane} {s L K W P : ℝ} {η : Plane → ℝ} {F : Fin 2 → Plane → ℝ}
  {B : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}

private theorem graphbound_test_const (hs : 0 < s) {g : Plane → ℝ}
    (hi : IntegrableOn g (ball x (2 * s))) (hc : Continuous η)
    (h1 : ∀ y ∈ ball x s, η y = 1) (hbη : ∀ y, |η y| ≤ 1) (hnη : ∀ y, 0 ≤ η y)
    (hp : (∫ y in ball x (2 * s), |g y + c|) ≤ P * s ^ 2)
    (hh : |∫ y in ball x (2 * s), η y * g y| ≤ W * s ^ 2)
    (hj : IntegrableOn (fun y => η y * g y) (ball x (2 * s))) :
    |c| ≤ (P + W) / Real.pi := by
  let D := ball x (2 * s)
  have he : IntegrableOn η D := (hc.continuousOn.integrableOn_compact
    (isCompact_closedBall x (2 * s))).mono_set ball_subset_closedBall
  have hsub : ball x s ⊆ D := ball_subset_ball (by linarith)
  have hlow : Real.pi * s ^ 2 ≤ ∫ y in D, η y := by
    refine le_trans ?_ (setIntegral_mono_set he (ae_of_all _ hnη) (ae_of_all _ hsub))
    rw [setIntegral_congr_fun measurableSet_ball (show EqOn η (fun _ => 1) (ball x s) from h1),
      setIntegral_const, graph_disk_area _ hs, smul_eq_mul, mul_one, mul_comm]
  have hpair : |(∫ y in D, η y * g y) + c * ∫ y in D, η y| ≤ P * s ^ 2 := by
    rw [← integral_const_mul, ← integral_add hj (he.const_mul c)]
    refine (abs_integral_le_integral_abs).trans ((setIntegral_mono_on
      (hj.add (he.const_mul c)).abs (hi.add (integrableOn_const measure_ball_ne_top)).abs
      measurableSet_ball ?_).trans hp)
    intro y _
    change |η y * g y + c * η y| ≤ |g y + c|
    rw [mul_comm c, ← mul_add, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hbη y)
  have hpos : 0 ≤ ∫ y in D, η y := (show 0 ≤ Real.pi * s ^ 2 by positivity).trans hlow
  have ht := abs_sub ( (∫ y in D, η y * g y) + c * ∫ y in D, η y) (∫ y in D, η y * g y)
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hpos] at ht
  apply (le_div_iff₀ Real.pi_pos).mpr
  apply le_of_mul_le_mul_right _ (show 0 < s ^ 2 by positivity)
  rw [mul_assoc, add_mul]
  exact ((mul_le_mul_of_nonneg_left hlow (abs_nonneg _)).trans ht).trans (add_le_add hpair hh)

/-- Constant term in the contraction of a localized gradient field. -/
theorem graphbound_pairing (hs : 0 < s) (hL : 0 ≤ L) (hK : 0 ≤ K) (hW : 0 ≤ W)
    (hc : ContDiff ℝ 1 η) (hη : tsupport η ⊆ ball x (2 * s))
    (h1 : ∀ y ∈ ball x s, η y = 1) (hbη : ∀ y, |η y| ≤ 1) (hnη : ∀ y, 0 ≤ η y)
    (hd : ∀ y, ‖fderiv ℝ η y‖ ≤ L / s)
    (hF : ∀ y ∈ ball x (4 * s), ∀ j, ContDiffAt ℝ 1 (F j) y)
    (hb : ∀ y ∈ ball x (2 * s), ∀ j, |F j y| ≤ K * s) (hB : ∀ i j, |B i j| ≤ W)
    (hp : (∫ y in ball x (2 * s),
      |(∑ i, ∑ j, B i j * fderiv ℝ (F j) y (e i)) + c|) ≤ P * s ^ 2) :
    |c| ≤ (P + 4 * W * (4 * Real.pi * L * K)) / Real.pi := by
  let D := ball x (2 * s)
  let G := fun i j y => B i j * fderiv ℝ (F j) y (e i)
  let g := fun y => ∑ i, ∑ j, G i j y
  let U := fun i j y => η y * G i j y
  have hg (i j) : ContinuousOn (G i j) (closedBall x (2 * s)) := by
    intro y hy
    have h := hF y (closedBall_subset_ball (by linarith : 2 * s < 4 * s) hy) j
    have h' := (h.fderiv_right (m := 0) (by decide)).continuousAt
    exact (continuousAt_const.mul (h'.clm_apply continuousAt_const)).continuousWithinAt
  have hi {f : Plane → ℝ} (h : ContinuousOn f (closedBall x (2 * s))) : IntegrableOn f D :=
    (h.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hgc : ContinuousOn g (closedBall x (2 * s)) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => hg i j
  have hui (i j) : IntegrableOn (U i j) D := hi (hc.continuous.continuousOn.mul (hg i j))
  have hui' (i) : IntegrableOn (fun y => ∑ j, U i j y) D :=
    integrable_finsetSum _ fun j _ => hui i j
  have hbound (i j) : |∫ y in D, U i j y| ≤ W * (4 * Real.pi * L * K * s ^ 2) := by
    have h := graphbound_ibp hs hL hK hc hη hd (fun y hy => hF y hy j) (fun y hy => hb y hy j) i
    unfold U G
    simp_rw [mul_left_comm (η _) (B i j), integral_const_mul, abs_mul]
    exact mul_le_mul (hB i j) h (abs_nonneg _) hW
  refine graphbound_test_const hs (hi hgc) hc.continuous h1 hbη hnη hp ?_
    (hi (hc.continuous.continuousOn.mul hgc))
  have he (y) : η y * g y = ∑ i, ∑ j, U i j y := by
    simp only [g, U, Finset.mul_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hui' i)]
  calc
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, W * (4 * Real.pi * L * K * s ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [integral_finsetSum _ (fun j _ => hui i j)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hbound i j)
    _ = _ := by simp only [Fin.sum_univ_two]; ring

end RemovableSingularityLean.LocalGeometry
