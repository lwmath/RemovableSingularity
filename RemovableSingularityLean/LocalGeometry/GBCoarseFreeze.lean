/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBMomentScale
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral estimate with the coefficients frozen at the center

For §2, replacing the coefficient matrix by its
value at the center costs a factor of the radius against the local
L¹ mass of the Hessian.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private theorem coarse_pointwise {A B H : Mat} {K s : ℝ}
    (ht : |∑ i, ∑ j, B i j * H i j| ≤ K)
    (hl : ∀ i j, |A i j - B i j| ≤ K * s) :
    |∑ i, ∑ j, A i j * H i j| ≤ K + ∑ i, ∑ j, K * s * |H i j| := by
  have he : (∑ i, ∑ j, A i j * H i j) =
      (∑ i, ∑ j, B i j * H i j) + ∑ i, ∑ j, (A i j - B i j) * H i j := by
    simp only [sub_mul, Finset.sum_sub_distrib, add_sub_cancel]
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ht ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hl i j) (abs_nonneg _)

/-- Freeze a Lipschitz contraction of a continuous matrix field. -/
theorem graphbound_coarse_freeze {K M s : ℝ} {x : Plane} {A H : Plane → Mat}
    (hK : 0 < K) (hs : 0 < s)
    (hc : ∀ i j, ContinuousOn (fun y => H y i j) (closedBall x s))
    (ht : ∀ y ∈ ball x s, |∑ i, ∑ j, A y i j * H y i j| ≤ K)
    (hl : ∀ y ∈ ball x s, ∀ i j, |A x i j - A y i j| ≤ K * dist x y)
    (hm : ∀ i j, (∫ y in ball x s, |H y i j|) ≤ M * s) :
    (∫ y in ball x s, |∑ i, ∑ j, A x i j * H y i j|) ≤ (Real.pi * K + 4 * K * M) * s ^ 2 := by
  let f := fun y => |∑ i, ∑ j, A x i j * H y i j|
  let g := fun i j y => K * s * |H y i j|
  have hif : IntegrableOn f (ball x s) := by
    have h : ContinuousOn f (closedBall x s) := by
      unfold f
      apply ContinuousOn.abs
      exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        continuousOn_const.mul (hc i j)
    exact (h.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hig (i j) : IntegrableOn (g i j) (ball x s) :=
    (((hc i j).abs.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall).const_mul _
  have hig' (i) : IntegrableOn (fun y => ∑ j, g i j y) (ball x s) :=
    integrable_finsetSum _ fun j _ => hig i j
  have hig'' : IntegrableOn (fun y => ∑ i, ∑ j, g i j y) (ball x s) :=
    integrable_finsetSum _ fun i _ => hig' i
  have hconst : IntegrableOn (fun _ : Plane => K) (ball x s) :=
    integrableOn_const measure_ball_ne_top
  have hbound (i j) : (∫ y in ball x s, g i j y) ≤ K * s * (M * s) := by
    unfold g
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hm i j) (by positivity)
  have hsum : (∫ y in ball x s, ∑ i, ∑ j, g i j y) ≤ 4 * (K * s * (M * s)) := by
    rw [integral_finsetSum _ (fun i _ => hig' i)]
    calc
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, K * s * (M * s) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => hig i j)]
        exact Finset.sum_le_sum fun j _ => hbound i j
      _ = _ := by simp only [Fin.sum_univ_two]; ring
  calc
    _ ≤ ∫ y in ball x s, K + ∑ i, ∑ j, g i j y := by
      refine setIntegral_mono_on hif (hconst.add hig'') measurableSet_ball fun y hy => ?_
      apply coarse_pointwise (ht y hy)
      intro i j
      exact (hl y hy i j).trans (mul_le_mul_of_nonneg_left
        (by rw [dist_comm]; exact (mem_ball.mp hy).le) hK.le)
    _ ≤ _ := by
      rw [integral_add hconst hig'', setIntegral_const, smul_eq_mul, graph_disk_area x hs]
      linarith only [hsum]

end RemovableSingularityLean.LocalGeometry
