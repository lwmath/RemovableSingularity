/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhitePlanar
import RemovableSingularityLean.RemovalCriteria.WhiteLower
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform coefficients on rescaled tangent graphs

§2. On the fixed subchart, use the same compact
coefficient bounds and horizontal ellipticity as in the White argument.
Here both the scale and the Hessian bound vary. The normal in these
coefficients is the unnormalized area vector of the graph.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : E3) 1
local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
local notation "W" => Set.prod (closedBall (0 : E3) (1 / 2))
  (closedBall (0 : E3) 2 ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))

private theorem jet_lipschitz {q n : E3} {t s H : ℝ} {i : Plane →ₗᵢ[ℝ] E3} {v : Plane → ℝ}
    (hH : 0 ≤ H) (ht : 0 < t) (ht' : t ≤ 1) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    (hc : ∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y)
    (hd : ∀ y ∈ ball 0 s, ‖fderiv ℝ v y‖ ≤ 4 / 3)
    (hh : ∀ y ∈ ball 0 s, ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ H)
    (hp : ∀ y ∈ ball 0 s, ‖q + t • (i y + v y • n)‖ ≤ 1 / 2) :
    let Z := fun y => (q + t • (i y + v y • n), n - i (gradient v y))
    (∀ y ∈ ball 0 s, Z y ∈ W ∧ ⟪n, (Z y).2⟫ = 1) ∧
    ∀ y ∈ ball 0 s, ∀ z ∈ ball 0 s, dist (Z y) (Z z) ≤ (3 + H) * dist y z := by
  dsimp only
  constructor
  · intro y hy
    have hu : ⟪n, n - i (gradient v y)⟫ = 1 := by
      rw [inner_sub_right, hi, real_inner_self_eq_norm_sq, hn, one_pow, sub_zero]
    refine ⟨⟨mem_closedBall_zero_iff.mpr (hp y hy), mem_closedBall_zero_iff.mpr ?_, ?_⟩, hu⟩
    · have hsq := norm_sub_sq_real n (i (gradient v y))
      rw [hn, hi, i.norm_map, ← (toDual ℝ Plane).norm_map (gradient v y), toDual_gradient] at hsq
      nlinarith only [hsq, hd y hy, norm_nonneg (fderiv ℝ v y)]
    · change 1 ≤ ‖n - i (gradient v y)‖
      simpa only [hu, hn, one_mul] using real_inner_le_norm n (n - i (gradient v y))
  · intro y hy z hz
    have hconv := convex_ball (0 : Plane) s
    rw [Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    constructor
    · have h := hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun a ha => (hc a ha).differentiableAt (by norm_num)) hd hz hy
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le,
        add_sub_add_comm]
      refine (mul_le_of_le_one_left (norm_nonneg _) ht').trans ((norm_add_le _ _).trans ?_)
      rw [← map_sub, i.norm_map, ← sub_smul, norm_smul, hn, mul_one]
      linarith only [h, norm_nonneg (y - z), mul_nonneg hH (norm_nonneg (y - z))]
    · rw [sub_sub_sub_cancel_left, ← map_sub, i.norm_map, norm_sub_rev,
        ← (toDual ℝ Plane).norm_map (gradient v y - gradient v z), map_sub,
        toDual_gradient, toDual_gradient]
      refine (hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun a ha => ((hc a ha).fderiv_right (m := 1) (by decide)).differentiableAt
          one_ne_zero) hh hz hy).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem jet_quadratic (P : Bilin) (i : Plane →ₗᵢ[ℝ] E3) (w : Plane) :
    (∑ a, ∑ b, P (i (e a)) (i (e b)) * w a * w b) = P (i w) (i w) := by
  conv => rhs; rw [← (e).sum_repr w, map_sum, map_sum P, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_smul, smul_apply, smul_eq_mul, EuclideanSpace.basisFun_repr]
  ring

private theorem jet_entry {P : Bilin} {K : ℝ} (h : ‖P‖ ≤ K)
    (i : Plane →ₗᵢ[ℝ] E3) (a b : Fin 2) :
    |P (i (e a)) (i (e b))| ≤ K := by
  have he (j : Fin 2) : ‖i (e j)‖ = 1 := (i.norm_map _).trans ((e).orthonormal.1 j)
  have he' := (P (i (e a))).le_of_opNorm_le (P.le_of_opNorm_le h (i (e a))) (i (e b))
  rwa [Real.norm_eq_abs, he, he, mul_one, mul_one] at he'

/-- The nondivergence equation on the tangent graph has bounds chosen
before the center, frame, scale, disk and solution. The scale multiplies
the mixed derivative in the right hand side but not the leading part. -/
theorem graphbound_coefficients {F : E3 → E3 → ℝ} {l H M : ℝ}
    (hl : 0 < l) (hH : 0 ≤ H) (hM : 1 ≤ M)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hsize : ∀ z ∈ W, ‖fderiv ℝ (fderiv ℝ (F z.1)) z.2‖ ≤ M ∧ |mixedNormalTrace F z.1 z.2| ≤ M)
    (hlip : ∀ z ∈ W, ∀ w ∈ W,
      ‖fderiv ℝ (fderiv ℝ (F z.1)) z.2 - fderiv ℝ (fderiv ℝ (F w.1)) w.2‖ ≤ M * dist z w ∧
      |mixedNormalTrace F z.1 z.2 - mixedNormalTrace F w.1 w.2| ≤ M * dist z w)
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    let K := M * (3 + H)
    let ν := l / 48
    4 / 3 ≤ K ∧ H ≤ K ∧
    ∀ (q n : E3) (t s : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      (∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball 0 s, ‖fderiv ℝ v y‖ ≤ 4 / 3) →
      (∀ y ∈ ball 0 s, ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ H) →
      (∀ y ∈ ball 0 s, ‖q + t • (i y + v y • n)‖ ≤ 1 / 2) →
      let Z := fun y => (q + t • (i y + v y • n), n - i (gradient v y))
      let P := fun y => fderiv ℝ (fderiv ℝ (F (Z y).1)) (Z y).2
      let A := fun y => Matrix.of fun a b => P y (i (e a)) (i (e b))
      let f := fun y => t * mixedNormalTrace F (Z y).1 (Z y).2
      (∀ y ∈ ball 0 s, ∀ a b, A y a b = A y b a ∧ |A y a b| ≤ K) ∧
      (∀ y ∈ ball 0 s, ∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ a, ∑ b, A y a b * w a * w b) ∧
      (∀ y ∈ ball 0 s, ∀ z ∈ ball 0 s, ∀ a b, |A y a b - A z a b| ≤ K * dist y z) ∧
      (∀ y ∈ ball 0 s, |f y| ≤ K) ∧
      (∀ y ∈ ball 0 s, ∀ z ∈ ball 0 s, |f y - f z| ≤ K * dist y z) := by
  intro K ν
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hk : 3 + H ≤ K := le_mul_of_one_le_left (by positivity) hM
  have hm : M ≤ K := le_mul_of_one_le_right hM0.le (by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  intro q n t s i v ht ht' hn hi hc hd hb hp Z P A f
  obtain ⟨hpos, hdist⟩ := jet_lipschitz hH ht ht' hn hi hc hd hb hp
  have hmem (y) (hy : y ∈ ball 0 s) : (Z y).1 ∈ B :=
    closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) (hpos y hy).1.1
  have hreg (y) (hy : y ∈ ball 0 s) (z) (hz : z ≠ 0) : ContDiffAt ℝ 2 (F (Z y).1) z :=
    ((hf _ (hmem y hy) z hz).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      (f := fun w => ((Z y).1, w)) z (contDiffAt_const.prodMk contDiffAt_id)
  have hscale {b : ℝ} : |t * b| ≤ |b| := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_of_le_one_left (abs_nonneg _) ht'
  have hdist' (y) (hy : y ∈ ball 0 s) (z) (hz : z ∈ ball 0 s) :
      M * dist (Z y) (Z z) ≤ K * dist y z := by
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdist y hy z hz) hM0.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy a b
    have hN : (Z y).2 ≠ 0 := norm_pos_iff.mp (one_pos.trans_le (hpos y hy).1.2.2)
    exact ⟨(hreg y hy _ hN).isSymmSndFDerivAt (by norm_num) _ _,
      (jet_entry (hsize _ (hpos y hy).1).1 i a b).trans hm⟩
  · intro y hy w
    change l / 48 * ‖w‖ ^ 2 ≤ ∑ a, ∑ b, P y (i (e a)) (i (e b)) * w a * w b
    rw [jet_quadratic]
    have h := white_graph_elliptic hl (hh _ (hmem y hy)) (hreg y hy)
      (hell _ (hmem y hy)) hn ((mem_closedBall_zero_iff.mp (hpos y hy).1.2.1).trans (by norm_num))
      (hpos y hy).2 (hi w)
    rwa [i.norm_map] at h
  · intro y hy z hz a b
    exact (jet_entry (hlip _ (hpos y hy).1 _ (hpos z hz).1).1 i a b).trans (hdist' y hy z hz)
  · intro y hy
    exact hscale.trans ((hsize _ (hpos y hy).1).2.trans hm)
  · intro y hy z hz
    unfold f
    rw [← mul_sub]
    exact hscale.trans ((hlip _ (hpos y hy).1 _ (hpos z hz).1).2.trans (hdist' y hy z hz))

end RemovableSingularityLean.LocalGeometry
