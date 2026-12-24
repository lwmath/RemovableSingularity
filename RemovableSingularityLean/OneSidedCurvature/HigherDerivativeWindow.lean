/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherCovariantTensor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Covariant coefficient bounds near a parallel center

§4. Choose a strictly larger constant before shrinking
the disk. The connection is zero only at its center, so the estimate
continued to the smaller disk includes both connection terms.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {E : Fin 2 → Plane → E3} {B : Plane → Mat} {H V : Plane → ℝ} {M : ℝ}

private theorem higher_coefficient_continuous (v : Plane → Plane) (hv : ContinuousAt v 0)
    (hd : ∀ i, ContDiffAt ℝ 1 (E i) 0)
    (hb : ∀ i j, ContDiffAt ℝ 1 (fun y => B y i j) 0) (i j : Fin 2) :
    ContinuousAt (fun y => higherCovariant (B y) (higherPartial B y) E y (v y) i j) 0 := by
  have hc (i j) : ContinuousAt (fun y => higherConnection E y (v y) i j) 0 :=
    (((hd i).continuousAt_fderiv one_ne_zero).clm_apply hv).inner (hd j).continuousAt
  have hp (i j k) : ContinuousAt (fun y => higherPartial B y k i j) 0 :=
    ((hb i j).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hq (k) : ContinuousAt (fun y => (e).repr (v y) k) 0 :=
    (EuclideanSpace.proj k).continuous.continuousAt.comp (((e).repr.continuous.continuousAt).comp hv)
  simp only [higherCovariant, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  exact ((((hq 0).mul (hp i j 0)).add ((hq 1).mul (hp i j 1))).sub
    (((hc i 0).mul (hb 0 j).continuousAt).add ((hc i 1).mul (hb 1 j).continuousAt))).sub
    (((hb i 0).continuousAt.mul (hc j 0)).add ((hb i 1).continuousAt.mul (hc j 1)))

private theorem higher_parallel_center
    (hz : ∀ v, higherConnection E 0 v = 0) (v : Plane) (i j : Fin 2) (B : Plane → Mat) :
    higherCovariant (B 0) (higherPartial B 0) E 0 v i j =
      D (fun y => B y i j) 0 v := by
  simp only [higherCovariant, hz, Matrix.transpose_zero, zero_mul, mul_zero, sub_zero,
    Matrix.sum_apply, Matrix.smul_apply, higherPartial, Matrix.of_apply, ← map_smul,
    ← map_sum, (e).sum_repr]

theorem higher_derivative_window (Q : E3 →L[ℝ] Plane)
    (hd : ∀ i, ContDiffAt ℝ 1 (E i) 0) (hz : ∀ v, higherConnection E 0 v = 0)
    (hq : ∀ i, ‖Q (E i 0)‖ = 1)
    (hb : ∀ i j, ContDiffAt ℝ 1 (fun y => B y i j) 0)
    (hh : ContDiffAt ℝ 1 H 0) (hv : ContinuousAt V 0) (hv₀ : 0 < V 0)
    (hm : ∀ i j, ‖D (fun y => B y i j) 0‖ + ‖D H 0‖ ≤ M * V 0) :
    ∀ᶠ x in 𝓝 0,
      (∀ m i j, |higherCovariant (B x) (higherPartial B x) E x (Q (E m x)) i j| ≤
        (M + 1) * V x) ∧ (∀ m, |D H x (Q (E m x))| ≤ (M + 1) * V x) := by
  have hc (m) : ContinuousAt (fun y => Q (E m y)) 0 :=
    Q.continuous.continuousAt.comp (hd m).continuousAt
  have hv' : ContinuousAt (fun y => (M + 1) * V y) 0 := continuousAt_const.mul hv
  refine Eventually.and ?_ ?_
  · refine eventually_all.mpr fun m => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h := (higher_coefficient_continuous _ (hc m) hd hb i j).abs
    refine (h.eventually_lt hv' ?_).mono fun _ hy => hy.le
    rw [higher_parallel_center hz, ← Real.norm_eq_abs]
    refine ((D (fun y => B y i j) 0).le_opNorm _).trans_lt ?_
    rw [hq, mul_one]
    linarith only [hm i j, norm_nonneg (D H 0), hv₀]
  · refine eventually_all.mpr fun m => ?_
    have h := ((hh.continuousAt_fderiv one_ne_zero).clm_apply (hc m)).abs
    refine (h.eventually_lt hv' ?_).mono fun _ hy => hy.le
    rw [← Real.norm_eq_abs]
    refine ((D H 0).le_opNorm _).trans_lt ?_
    rw [hq, mul_one]
    linarith only [hm 0 0, norm_nonneg (D (fun y => B y 0 0) 0), hv₀]

end RemovableSingularityLean.OneSidedCurvature
