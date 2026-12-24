/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLJetUniform
import RemovableSingularityLean.LocalGeometry.SLJetElliptic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasilinear graph coefficients under a slope bound

§2. The Cartesian position of a graph point is
Lipschitz in the base variable. Its area vector difference is exactly
the difference of the slopes up to an isometry. The resulting bounds
for both coefficients require no control of the Hessian of the graph.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : E3) 1
local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ

private theorem slope_jet_dist {q n : E3} {t s M : ℝ} {i : Plane →ₗᵢ[ℝ] E3} {v : Plane → ℝ}
    (hM : 0 < M) (ht : 0 < t) (ht' : t ≤ 1) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    (hc : ∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y)
    (hd : ∀ y ∈ ball 0 s, ‖fderiv ℝ v y‖ ≤ M)
    (hp : ∀ y ∈ ball 0 s, q + t • (i y + v y • n) ∈ B) :
    let Z := fun y => (q + t • (i y + v y • n), n - i (gradient v y))
    let W := B ×ˢ (closedBall (0 : E3) (1 + M) ∩ {u : E3 | ⟪n, u⟫ = 1})
    (∀ y ∈ ball 0 s, Z y ∈ W) ∧
    ∀ y ∈ ball 0 s, ∀ z ∈ ball 0 s,
      dist (Z y) (Z z) ≤ (1 + M) * (dist y z + ‖fderiv ℝ v y - fderiv ℝ v z‖) := by
  dsimp only
  constructor
  · intro y hy
    refine ⟨hp y hy, mem_closedBall_zero_iff.mpr ((norm_sub_le _ _).trans ?_), ?_⟩
    · rw [hn, i.norm_map, ← (toDual ℝ Plane).norm_map (gradient v y), toDual_gradient]
      exact add_le_add_right (hd y hy) _
    · change ⟪n, n - i (gradient v y)⟫ = 1
      rw [inner_sub_right, hi, real_inner_self_eq_norm_sq, hn, one_pow, sub_zero]
  · intro y hy z hz
    rw [Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    constructor
    · have h := (convex_ball (0 : Plane) s).norm_image_sub_le_of_norm_fderiv_le
        (fun a ha => (hc a ha).differentiableAt (by norm_num)) hd hz hy
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le,
        add_sub_add_comm]
      refine (mul_le_of_le_one_left (norm_nonneg _) ht').trans ((norm_add_le _ _).trans ?_)
      rw [← map_sub, i.norm_map, ← sub_smul, norm_smul, hn, mul_one]
      refine (add_le_add_right h _).trans ?_
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
    · rw [sub_sub_sub_cancel_left, ← map_sub, i.norm_map, norm_sub_rev,
        ← (toDual ℝ Plane).norm_map (gradient v y - gradient v z), map_sub,
        toDual_gradient, toDual_gradient]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hM.le))

private theorem slope_quadratic (P : Bilin) (i : Plane →ₗᵢ[ℝ] E3) (w : Plane) :
    (∑ a, ∑ b, P (i (e a)) (i (e b)) * w a * w b) = P (i w) (i w) := by
  conv => rhs; rw [← (e).sum_repr w, map_sum, map_sum P, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_smul, smul_apply, smul_eq_mul, EuclideanSpace.basisFun_repr]
  ring

private theorem slope_entry {P : Bilin} {K : ℝ} (h : ‖P‖ ≤ K)
    (i : Plane →ₗᵢ[ℝ] E3) (a b : Fin 2) :
    |P (i (e a)) (i (e b))| ≤ K := by
  have he (j : Fin 2) : ‖i (e j)‖ = 1 := (i.norm_map _).trans ((e).orthonormal.1 j)
  have he' := (P (i (e a))).le_of_opNorm_le (P.le_of_opNorm_le h (i (e a))) (i (e b))
  rwa [Real.norm_eq_abs, he, he, mul_one, mul_one] at he'

/-- Uniform ellipticity and Lipschitz estimates in base and slope.
The constants are independent of the integrand, scale, disk and solution. -/
theorem slope_graphbound_coefficients {l L M : ℝ}
    (hl : 0 < l) (hL : 0 < L) (hM : 0 < M) :
    ∃ K ν : ℝ, 0 < K ∧ 0 < ν ∧ M ≤ K ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
    ∀ (q n : E3) (t s : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      (∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball 0 s, ‖fderiv ℝ v y‖ ≤ M) →
      (∀ y ∈ ball 0 s, q + t • (i y + v y • n) ∈ B) →
      let Z := fun y => (q + t • (i y + v y • n), n - i (gradient v y))
      let P := fun y => fderiv ℝ (fderiv ℝ (F (Z y).1)) (Z y).2
      let A := fun y => Matrix.of fun a b => P y (i (e a)) (i (e b))
      let f := fun y => t * mixedNormalTrace F (Z y).1 (Z y).2
      (∀ y ∈ ball 0 s, ∀ a b, A y a b = A y b a ∧ |A y a b| ≤ K) ∧
      (∀ y ∈ ball 0 s, ∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ a, ∑ b, A y a b * w a * w b) ∧
      (∀ y ∈ ball 0 s, ∀ z ∈ ball 0 s, ∀ a b,
        |A y a b - A z a b| ≤ K * (dist y z + ‖fderiv ℝ v y - fderiv ℝ v z‖)) ∧
      (∀ y ∈ ball 0 s, |f y| ≤ K) ∧
      (∀ y ∈ ball 0 s, ∀ z ∈ ball 0 s,
        |f y - f z| ≤ K * (dist y z + ‖fderiv ℝ v y - fderiv ℝ v z‖)) := by
  let R := 1 + M
  let C := 3 * (R * L)
  let K := max M (C * R)
  have hR : 1 ≤ R := le_add_of_nonneg_right hM.le
  have hC : 0 ≤ C := by unfold C R; positivity
  have hK : C * R ≤ K := le_max_right _ _
  have hCK := (le_mul_of_one_le_right hC hR).trans hK
  refine ⟨K, l / R ^ 3, hM.trans_le (le_max_left _ _), by unfold R; positivity,
    le_max_left _ _, ?_⟩
  intro F hh hf hu hell q n t s i v ht ht' hn hi hc hd hp Z P A f
  obtain ⟨hpos, hdist⟩ := slope_jet_dist hM ht ht' hn hi hc hd hp
  obtain ⟨hsize, hlip⟩ := slope_uniform_coefficients R hn hh hf (fun x hx u hu' =>
    (hu x hx u hu').2)
  have hreg (y) (hy : y ∈ ball 0 s) (z) (hz : z ≠ 0) : ContDiffAt ℝ 2 (F (Z y).1) z :=
    ((hf _ (hp y hy) z hz).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      (f := fun w => ((Z y).1, w)) z (contDiffAt_const.prodMk contDiffAt_id)
  have hscale {b : ℝ} : |t * b| ≤ |b| := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_of_le_one_left (abs_nonneg _) ht'
  have hdist' (y) (hy : y ∈ ball 0 s) (z) (hz : z ∈ ball 0 s) :
      C * dist (Z y) (Z z) ≤ K * (dist y z + ‖fderiv ℝ v y - fderiv ℝ v z‖) := by
    refine (mul_le_mul_of_nonneg_left (hdist y hy z hz) hC).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy a b
    have hN : (Z y).2 ≠ 0 := by
      have h : ⟪n, (Z y).2⟫ = 1 := (hpos y hy).2.2
      intro hzero
      rw [hzero, inner_zero_right] at h
      exact zero_ne_one h
    exact ⟨(hreg y hy _ hN).isSymmSndFDerivAt (by norm_num) _ _,
      (slope_entry (hsize _ (hpos y hy)).1 i a b).trans hCK⟩
  · intro y hy w
    change l / R ^ 3 * ‖w‖ ^ 2 ≤ ∑ a, ∑ b, P y (i (e a)) (i (e b)) * w a * w b
    rw [slope_quadratic]
    have h := slope_graph_elliptic hl (hh _ (hp y hy)) (hreg y hy)
      (hell _ (hp y hy)) hn (mem_closedBall_zero_iff.mp (hpos y hy).2.1)
      (hpos y hy).2.2 (hi w)
    rwa [i.norm_map] at h
  · intro y hy z hz a b
    exact (slope_entry (hlip _ (hpos y hy) _ (hpos z hz)).1 i a b).trans (hdist' y hy z hz)
  · intro y hy
    exact hscale.trans ((hsize _ (hpos y hy)).2.trans hCK)
  · intro y hy z hz
    unfold f
    rw [← mul_sub]
    exact hscale.trans ((hlip _ (hpos y hy) _ (hpos z hz)).2.trans (hdist' y hy z hz))

end RemovableSingularityLean.LocalGeometry
