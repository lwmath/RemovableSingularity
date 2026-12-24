/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLObstruction
import RemovableSingularityLean.LocalGeometry.SLPick
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interior Hessian control from bounded slope

§2. At a large weighted maximum rescale by the reciprocal
Hessian norm. The previously proved exclusion on a fixed large disk
then contradicts the normalization. Only the slope, ellipticity and
two-point structural bounds enter the choice of constants.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ


/-- Interior bound without any prescribed modulus of the initial Hessian. -/
theorem slope_hessian {r ν K : ℝ} (hr : r < 1) (hν : 0 < ν) (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : Plane → Mat) (f u : Plane → ℝ),
      (∀ x ∈ ball (0 : Plane) 1, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ ball (0 : Plane) 1, ‖fderiv ℝ u x‖ ≤ K) →
      (∀ x ∈ ball (0 : Plane) 1, ∀ i j, A x i j = A x j i ∧ |A x i j| ≤ K) →
      (∀ x ∈ ball (0 : Plane) 1, ∀ v : Plane,
        ν * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * v i * v j) →
      (∀ x ∈ ball (0 : Plane) 1, |f x| ≤ K) →
      (∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1, ∀ i j,
        |A x i j - A y i j| ≤ K * (dist x y + ‖fderiv ℝ u x - fderiv ℝ u y‖)) →
      (∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1,
        |f x - f y| ≤ K * (dist x y + ‖fderiv ℝ u x - fderiv ℝ u y‖)) →
      (∀ x ∈ ball (0 : Plane) 1,
        (∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x (e i) (e j)) = f x) →
      ∀ x ∈ ball (0 : Plane) r, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ B := by
  obtain ⟨R, δ, hR, hδ, hobs⟩ := slope_obstruction hν hK
  obtain ⟨B, hB, hpick⟩ := slope_pick hr (zero_lt_one.trans hR)
    (show 0 < min 1 (δ / K) by positivity)
  refine ⟨B, hB, ?_⟩
  intro A f u hc hd ha he hf hal hfl heq x hx
  by_contra! hbig
  let F := fun z => ‖fderiv ℝ (fderiv ℝ u) z‖
  have hF : ContinuousOn F (ball (0 : Plane) 1) := by
    intro z hz
    have h := ((hc z hz).fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)
    exact h.continuousAt.norm.continuousWithinAt
  obtain ⟨a, t, ht, ht', hnorm, hsub⟩ :=
    hpick F hF (fun z _ => norm_nonneg (fderiv ℝ (fderiv ℝ u) z)) ⟨x, hx, hbig⟩
  let α := fun z => a + t • z
  let w := fun z => t⁻¹ * u (α z)
  have ht1 := (le_min_iff.mp ht').1
  have htK := (le_div_iff₀ hK).mp (le_min_iff.mp ht').2
  have hs (z) (hz : z ∈ ball (0 : Plane) R) : α z ∈ ball (0 : Plane) 1 := (hsub z hz).1
  obtain ⟨hw, hh, hn⟩ := slope_scale u a ht
  have hdist (y z : Plane) : dist (α y) (α z) ≤ dist y z := by
    rw [dist_eq_norm, dist_eq_norm, show α y - α z = t • (y - z) by
      unfold α; rw [add_sub_add_left_eq_sub, smul_sub], norm_smul_of_nonneg ht.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  have hjet (y z : Plane) : K * (dist (α y) (α z) + ‖fderiv ℝ u (α y) - fderiv ℝ u (α z)‖) ≤
      K * (dist y z + ‖fderiv ℝ w y - fderiv ℝ w z‖) := by
    rw [hw, hw]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (hdist y z) _) hK.le
  apply hobs (fun y => A (α y)) (fun y => t * f (α y)) w
  · intro y hy
    exact contDiffAt_const.mul ((hc _ (hs y hy)).comp (f := α) y
      (contDiffAt_const.add (contDiffAt_id.const_smul t)))
  · intro y hy
    rw [hw]
    exact hd _ (hs y hy)
  · intro y hy
    rw [hn]
    exact (hsub y hy).2
  · exact fun y hy => ha _ (hs y hy)
  · exact fun y hy => he _ (hs y hy)
  · intro y hy
    rw [abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (hf _ (hs y hy)) ht.le).trans htK
  · exact fun y hy z hz i j => (hal _ (hs y hy) _ (hs z hz) i j).trans (hjet y z)
  · intro y hy z hz
    rw [← mul_sub, abs_mul, abs_of_pos ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans
      ((hfl _ (hs y hy) _ (hs z hz)).trans (hjet y z))
  · intro y hy
    rw [hh, ← heq _ (hs y hy)]
    simp only [α, Finset.mul_sum, smul_apply, smul_eq_mul, mul_left_comm]
  · rw [hn]
    simpa only [smul_zero, add_zero] using hnorm

end RemovableSingularityLean.LocalGeometry
