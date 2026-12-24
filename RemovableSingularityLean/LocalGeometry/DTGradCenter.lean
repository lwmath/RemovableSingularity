/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBZygmund
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A centered difference test for nonvanishing

For the sheet estimate in §2 the gradient satisfies an interior
Zygmund bound after normalization. Apply the mean value theorem to the
odd part on each axis. A unit gradient forces a uniform lower bound on
the size of the function.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem dt_axis {v : Plane → ℝ} {M t B : ℝ} (i : Fin 2)
    (ht : 0 < t) (ht' : t < 1) (hm : 0 ≤ M) (hmt : M * t ≤ 1 / 4)
    (hb : B ≤ t / 8)
    (hc : ∀ y ∈ ball (0 : Plane) 1, ContDiffAt ℝ 2 v y)
    (hv : ∀ y ∈ ball (0 : Plane) 1, |v y| ≤ B)
    (hz : ∀ h : Plane, ‖h‖ ≤ t →
      |D v h (e i) + D v (-h) (e i) - 2 * D v 0 (e i)| ≤ M * ‖h‖) :
    |D v 0 (e i)| ≤ 1 / 4 := by
  let f := fun u : ℝ => v (u • e i) - v (-(u • e i))
  let g := fun u : ℝ => D v (u • e i) (e i) + D v (-(u • e i)) (e i)
  have hn (u : ℝ) (hu : u ∈ Icc 0 t) : ‖u • e i‖ ≤ t := by
    rw [norm_smul_of_nonneg hu.1, (e).orthonormal.1 i, mul_one]
    exact hu.2
  have hp (u : ℝ) (hu : u ∈ Icc 0 t) : u • e i ∈ ball (0 : Plane) 1 :=
    mem_ball_zero_iff.mpr ((hn u hu).trans_lt ht')
  have ha (u : ℝ) (hu : u ∈ Icc 0 t) : -(u • e i) ∈ ball (0 : Plane) 1 := by
    rw [mem_ball_zero_iff, norm_neg]
    exact (hn u hu).trans_lt ht'
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivAt f (g u) u := by
    have hu' : HasDerivAt (fun s : ℝ => s • e i) (e i) u := by
      simpa only [one_smul] using (hasDerivAt_id' u).smul_const (e i)
    have h₁ := ((hc _ (hp u hu)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u hu'
    have h₂ := ((hc _ (ha u hu)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u hu'.neg
    simpa only [f, g, Pi.sub_def, Function.comp_def, Pi.neg_def, map_neg, sub_neg_eq_add]
      using h₁.sub h₂
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g ht
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hg : |g u| ≤ 1 / 4 := by
    rw [he, show f 0 = 0 by simp [f], sub_zero, sub_zero, abs_div, abs_of_pos ht,
      div_le_iff₀ ht]
    have ht₀ := right_mem_Icc.mpr ht.le
    refine (abs_sub _ _).trans ((add_le_add (hv _ (hp t ht₀)) (hv _ (ha t ht₀))).trans ?_)
    linarith only [hb]
  have hu' := hn u (Ioo_subset_Icc_self hu)
  have hg' : |g u - 2 * D v 0 (e i)| ≤ 1 / 4 :=
    (hz _ hu').trans ((mul_le_mul_of_nonneg_left hu' hm).trans hmt)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hg, abs_le.mp hg']

private theorem dt_small_gradient {L : Plane →L[ℝ] ℝ} (h : ∀ i, |L (e i)| ≤ 1 / 4) :
    ‖L‖ ≤ 1 / 2 := by
  refine L.opNorm_le_bound (by norm_num) fun x => ?_
  conv_lhs => rw [← (e).sum_repr x, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖x‖ * (1 / 4)) ?_).trans ?_)
  · intro i _
    rw [map_smul, norm_smul, EuclideanSpace.basisFun_repr, Real.norm_eq_abs (L _)]
    exact mul_le_mul (PiLp.norm_apply_le x i) (h i) (abs_nonneg _) (norm_nonneg _)
  · simp only [Fin.sum_univ_two]
    linarith

/-- At fixed ellipticity and Lipschitz bounds, small height and bounded
gradient force a smaller gradient at the center. -/
theorem dt_gradient_drop {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (A : Plane → Mat) (v : Plane → ℝ),
      (∀ y ∈ ball (0 : Plane) 1, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball 0 1, |v y| ≤ δ) →
      (∀ y ∈ ball 0 1, ‖D v y‖ ≤ K) →
      (∀ y ∈ ball 0 1, ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ K) →
      (∀ y ∈ ball 0 1, ∀ z : Plane,
        ν * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * z i * z j) →
      (∀ y ∈ ball 0 1, |∑ i, ∑ j, A y i j * D (D v) y (e i) (e j)| ≤ K) →
      (∀ y ∈ ball 0 1, ∀ z ∈ ball 0 1, ∀ i j, |A y i j - A z i j| ≤ K * dist y z) →
      ‖D v 0‖ ≤ 1 / 2 := by
  obtain ⟨M,d,hM,hd,hz⟩ := graph_zygmund (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 < 1) hν hK
  let t := min (min d (1/2)) ((1/4) / M)
  have ht : 0 < t := by unfold t; positivity
  have htd : t ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have ht₂ : t ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hmt : M * t ≤ 1/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (min_le_right _ _)
  refine ⟨t/8,by positivity,by linarith only [ht₂],?_⟩
  intro A v hc hv hg ha he hf hl
  apply dt_small_gradient
  intro i
  apply dt_axis i ht (by linarith only [ht₂]) hM.le hmt le_rfl hc hv
  intro h hh
  simpa only [zero_add, zero_sub] using
    hz A v hc hg ha he hf hl i 0 (mem_ball_self (by norm_num)) h (hh.trans htd)

end RemovableSingularityLean.LocalGeometry
