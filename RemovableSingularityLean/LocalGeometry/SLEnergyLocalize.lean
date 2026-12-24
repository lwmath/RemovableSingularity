/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Localizing a bounded gradient

§2. Keep the pointwise derivative of an arbitrary cutoff in both
the elliptic contraction and the curl error, to use planar capacity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem slope_localize {K R δ : ℝ} (hK : 0 < K) (hR : 1 < R) (hδ : 0 < δ)
    {η : Plane → ℝ} (hc : ContDiff ℝ 1 η) (hsup : tsupport η ⊆ ball (0 : Plane) R)
    (h1 : ∀ y ∈ ball (0 : Plane) 1, η y = 1) (hb : ∀ y, |η y| ≤ 1)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {u : Plane → ℝ}
    (hu : ∀ y ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 u y)
    (hd : ∀ y ∈ ball (0 : Plane) R, ‖D u y‖ ≤ K)
    (ha : ∀ y ∈ ball (0 : Plane) R, ∀ i j, |A y i j| ≤ K)
    (htr : ∀ y ∈ ball (0 : Plane) R, |∑ i, ∑ j, A y i j * D (D u) y (e i) (e j)| ≤ δ) :
    let B := fun y => δ + (4*K^2 + 2*K)*‖D η y‖
    ∃ F : Fin 2 → Plane → ℝ,
      (∀ j, ContDiff ℝ 1 (F j)) ∧ (∀ j, tsupport (F j) ⊆ ball (0 : Plane) R) ∧
      (∀ y ∈ ball (0 : Plane) 1, ∀ i j, D (F j) y (e i) = D (D u) y (e i) (e j)) ∧
      (∀ y ∈ ball (0 : Plane) R, |∑ i, ∑ j, A y i j * D (F j) y (e i)| ≤ B y) ∧
      (∀ y ∈ ball (0 : Plane) R, |D (F 0) y (e 1) - D (F 1) y (e 0)| ≤ B y) := by
  intro B
  let G := fun j y => D u y (e j)
  let F := fun j y => η y * G j y
  have hg := fun y hy j => graphbound_gradient_at (hu y hy) (e j)
  have he (y) (hy : y ∈ ball (0 : Plane) R) (i j : Fin 2) :
      D (F j) y (e i) = η y * D (D u) y (e i) (e j) + G j y * D η y (e i) := by
    unfold F
    rw [fderiv_fun_mul (hc.differentiable one_ne_zero y)
      ((hg y hy j).1.differentiableAt one_ne_zero)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      G, (hg y hy j).2]
  have hE (y) (hy : y ∈ ball (0 : Plane) R) (i j : Fin 2) :
      |G j y * D η y (e i)| ≤ K*‖D η y‖ := by
    have hi := (D η y).le_opNorm (e i)
    have hj := (D u y).le_of_opNorm_le (hd y hy) (e j)
    simp only [Real.norm_eq_abs, (e).orthonormal.1, mul_one] at hi hj
    rw [abs_mul]
    exact mul_le_mul hj hi (abs_nonneg _) hK.le
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases h : y ∈ tsupport η
    · exact hc.contDiffAt.mul (hg _ (hsup h) _).1
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      simp only [F, hz, Pi.zero_apply, zero_mul]
  · exact fun _ => tsupport_mul_subset_left.trans hsup
  · intro y hy i j
    have heq : F j =ᶠ[𝓝 y] G j := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      simp only [F, h1 z hz, one_mul]
    rw [heq.fderiv_eq]
    exact (hg y (ball_subset_ball hR.le hy) j).2 _
  · intro y hy
    let E := fun i j => A y i j * (G j y * D η y (e i))
    have hE' (i j) : |E i j| ≤ K * (K*‖D η y‖) := by
      unfold E
      rw [abs_mul]
      exact mul_le_mul (ha y hy i j) (hE y hy i j) (abs_nonneg _) hK.le
    have hid : (∑ i, ∑ j, A y i j * D (F j) y (e i)) =
        η y * (∑ i, ∑ j, A y i j * D (D u) y (e i) (e j)) + ∑ i, ∑ j, E i j := by
      simp only [he y hy, Finset.mul_sum, ← Finset.sum_add_distrib, E]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul (hb y) (htr y hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
    · simp only [Fin.sum_univ_two]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
      linarith only [hE' 0 0, hE' 0 1, hE' 1 0, hE' 1 1, mul_nonneg hK.le (norm_nonneg (D η y))]
  · intro y hy
    rw [he y hy, he y hy, (hu y hy).isSymmSndFDerivAt (by norm_num) (e 1) (e 0),
      add_sub_add_left_eq_sub]
    refine (abs_sub _ _).trans ((add_le_add (hE y hy 1 0) (hE y hy 0 1)).trans ?_)
    unfold B
    linarith only [hδ, mul_nonneg (sq_nonneg K) (norm_nonneg (D η y))]

end RemovableSingularityLean.LocalGeometry
