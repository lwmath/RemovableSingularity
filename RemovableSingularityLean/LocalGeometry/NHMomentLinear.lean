/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHMomentNorm
public import RemovableSingularityLean.LocalGeometry.GBWeakEquation
import RemovableSingularityLean.LocalGeometry.GBMomentElliptic
import RemovableSingularityLean.LocalGeometry.GBZygmund
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hessian translation estimates for a linear equation

§2. Treat all directions at once by normalizing the
translation. Take the integer moment of the quotient before any
passage to weak derivatives.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

theorem nh_moment_linear {r R ν K : ℝ} (hr : 0 < r) (hrR : r < R)
    (hν : 0 < ν) (hK : 0 < K) (n : ℕ) (hn : 2 ≤ n) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ r + d < R ∧
    ∀ (A : Plane → Mat) (f u : Plane → ℝ),
      (∀ x ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ ball (0 : Plane) R, ‖D (D u) x‖ ≤ K) →
      (∀ x ∈ ball (0 : Plane) R, ∀ i j, A x i j = A x j i ∧ |A x i j| ≤ K) →
      (∀ x ∈ ball (0 : Plane) R, ∀ v : Plane,
        ν * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * v i * v j) →
      (∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R, ∀ i j,
        |A x i j - A y i j| ≤ K * dist x y) →
      (∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R,
        |f x - f y| ≤ K * dist x y) →
      (∀ x ∈ ball (0 : Plane) R, (∑ i, ∑ j, A x i j * D (D u) x (e i) (e j)) = f x) →
      ∀ z : Plane, ‖z‖ ≤ d →
        (∫ x in ball 0 r, ‖D (D u) (x + z) - D (D u) x‖ ^ n) ≤ C * ‖z‖ ^ n := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  obtain ⟨a, hra, has⟩ := exists_between hrs
  let L := K + 4 * K * K
  have hKL : K ≤ L := le_add_of_nonneg_right (by positivity)
  have hL : 0 < L := hK.trans_le hKL
  obtain ⟨M, d, hm, hd, hz⟩ := graph_zygmund (hr.trans hra) has hν hL
  obtain ⟨B, hB, hbound⟩ := graphbound_moment_of_zygmund hr hra hν hL hm.le hd n
  let C := 4 ^ n * (4 * B) + 1
  refine ⟨C, R - s, by unfold C; positivity, sub_pos.mpr hsR, by linarith, ?_⟩
  intro A f u hu hb hsym hell hA hf he z hnorm
  by_cases h0 : z = 0
  · have hn' : n ≠ 0 := by omega
    have hz' : ‖(0 : Plane →L[ℝ] Plane →L[ℝ] ℝ)‖ = 0 :=
      (norm_eq_zero (E := Plane →L[ℝ] Plane →L[ℝ] ℝ)).mpr rfl
    simp [h0, hn', hz']
  let v := NormedSpace.normalize z
  let w := fun x => (u (x + ‖z‖ • v) - u x) / ‖z‖
  have hsub : ball (0 : Plane) s ⊆ ball 0 R := ball_subset_ball hsR.le
  have hs : ball (0 : Plane) a ⊆ ball 0 s := ball_subset_ball has.le
  have hsym' (x) (hx : x ∈ ball (0 : Plane) s) (i j) :
      A x i j = A x j i ∧ |A x i j| ≤ L :=
    ⟨(hsym x (hsub hx) i j).1, (hsym x (hsub hx) i j).2.trans hKL⟩
  have hA' (x) (hx : x ∈ ball (0 : Plane) s) (y) (hy : y ∈ ball (0 : Plane) s) (i j) :
      |A x i j - A y i j| ≤ L * dist x y :=
    (hA x (hsub hx) y (hsub hy) i j).trans (mul_le_mul_of_nonneg_right hKL dist_nonneg)
  have he' (x) (hx : x ∈ ball (0 : Plane) s) := hell x (hsub hx)
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize h0
  have h := graph_quotient_estimates hK.le hv (norm_pos_iff.mpr h0)
    (show s + ‖z‖ ≤ R by linarith) hu hb hA hf he
  have hz' := hz A w (fun x hx => (h x hx).1) (fun x hx => (h x hx).2.1.trans hKL)
    hsym' he' (fun x hx => (h x hx).2.2.1) hA'
  have hq := hbound A w (fun x hx => (h x (hs hx)).1)
    (fun x hx => (h x (hs hx)).2.1.trans hKL)
    (fun x hx i j => (hsym' x (hs hx) i j).2) (fun x hx => he' x (hs hx))
    (fun x hx => (h x (hs hx)).2.2.1)
    (fun x hx y hy => hA' x (hs hx) y (hs hy)) hz'
  have hc : ContinuousOn (D (D w)) (closedBall 0 r) := by
    intro x hx
    have hc' : ContDiffAt ℝ 2 w x := (h x (closedBall_subset_ball hrs hx)).1
    exact (((hc'.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0)
      le_rfl).continuousAt).continuousWithinAt
  have hw : (∫ x in ball 0 r, ‖D (D w) x‖ ^ n) ≤ C :=
    (nh_moment_norm hc hq).trans (le_add_of_nonneg_right zero_le_one)
  rw [mul_comm C]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  have hident : D (D u) (x + z) - D (D u) x = ‖z‖ • D (D w) x := by
    refine ContinuousLinearMap.ext fun i => ContinuousLinearMap.ext fun j => ?_
    have hq' : D (D w) x i j = (D (D u) (x + z) i j - D (D u) x i j) / ‖z‖ := by
      simpa only [w, v, NormedSpace.norm_smul_normalize] using
        (h x (ball_subset_ball hrs.le hx)).2.2.2 i j
    rw [sub_apply, sub_apply, smul_apply, smul_apply, smul_eq_mul, hq',
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
  rw [hident, norm_smul_of_nonneg (norm_nonneg z) (D (D w) x), mul_pow]

end RemovableSingularityLean.LocalGeometry
