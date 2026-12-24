/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTJetResidual
import RemovableSingularityLean.LocalGeometry.SLJetUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lipschitz bound in height and slope for the scalar residual

§2. Use the same affine slice for both arguments and a
uniform upper bound on the norm of the lower Hessian.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

local notation "Jet" => ℝ × Plane
local notation "Hess" => Plane →L[ℝ] Plane →L[ℝ] ℝ

variable {F : E3 → E3 → ℝ} {q n : E3} {t : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
  {y : Plane} {T : Hess} {p : Jet}

theorem dt_jet_position
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0) (p : Jet) :
    ⟪n, (dtArguments q n t i y p).2⟫ = 1 := by
  simp only [dtArguments, inner_sub_right, hi, real_inner_self_eq_norm_sq, hn, one_pow, sub_zero]

theorem dt_jet_regular (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hp : (dtArguments q n t i y p).1 ∈ Ω) :
    ContDiffAt ℝ 3 (Function.uncurry F) (dtArguments q n t i y p) := by
  refine hf _ hp _ ?_
  have h : ⟪n, (dtArguments q n t i y p).2⟫ = 1 := dt_jet_position hn hi p
  intro hz
  change (dtArguments q n t i y p).2 = 0 at hz
  rw [hz, inner_zero_right] at h
  exact zero_ne_one h

theorem dt_arguments_lipschitz (q : E3) (y : Plane) (i : Plane →ₗᵢ[ℝ] E3)
    (ht : 0 < t) (ht' : t ≤ 1) (hn : ‖n‖ = 1) (p r : Jet) :
    dist (dtArguments q n t i y p) (dtArguments q n t i y r) ≤ ‖p - r‖ := by
  rw [dtArguments, dtArguments, Prod.dist_eq, dist_eq_norm, dist_eq_norm, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, add_sub_add_left_eq_sub, ← smul_sub,
    ← sub_smul, norm_smul, Real.norm_of_nonneg ht.le, hn, mul_one, sub_sub_sub_cancel_left,
    ← map_sub, i.norm_map, norm_sub_rev r.2]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) ht') le_rfl

private theorem dt_residual_sub_le {X Y : E3 × E3} {B H : ℝ} (hB : 0 ≤ B)
    (i : Plane →ₗᵢ[ℝ] E3) (ht : 0 < t) (ht' : t ≤ 1)
    (hT : ‖T‖ ≤ H)
    (hP : ‖D (D (F X.1)) X.2 - D (D (F Y.1)) Y.2‖ ≤ B)
    (hf : |mixedNormalTrace F X.1 X.2 - mixedNormalTrace F Y.1 Y.2| ≤ B) :
    let R := fun z : E3 × E3 => t * mixedNormalTrace F z.1 z.2 -
      ∑ a, ∑ b, D (D (F z.1)) z.2 (i (e a)) (i (e b)) * T (e a) (e b)
    |R X - R Y| ≤ B * (1 + 4 * H) := by
  intro R
  let P := D (D (F X.1)) X.2 - D (D (F Y.1)) Y.2
  have he (j : Fin 2) : ‖i (e j)‖ = 1 := (i.norm_map _).trans ((e).orthonormal.1 j)
  have he' (j : Fin 2) : ‖e j‖ = 1 := (e).orthonormal.1 j
  have hb (a b : Fin 2) : |P (i (e a)) (i (e b)) * T (e a) (e b)| ≤ B * H := by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) hB
    · simpa only [Real.norm_eq_abs, he, mul_one] using
        (P (i (e a))).le_of_opNorm_le (P.le_of_opNorm_le hP (i (e a))) (i (e b))
    · simpa only [Real.norm_eq_abs, he', mul_one] using
        (T (e a)).le_of_opNorm_le (T.le_of_opNorm_le hT (e a)) (e b)
  unfold R
  rw [sub_sub_sub_comm, ← mul_sub]
  refine (abs_sub _ _).trans (le_trans (b := B + ∑ _ : Fin 2, ∑ _ : Fin 2, B * H)
    (add_le_add ?_ ?_) ?_)
  · rw [abs_mul, abs_of_pos ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans hf
  · simp only [← Finset.sum_sub_distrib, ← sub_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hb a b)
  · simp only [Fin.sum_univ_two]
    exact le_of_eq (by ring)

theorem dt_residual_lipschitz {M L H : ℝ}
    (hM : 0 < M) (hL : 0 < L)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hU : ∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
      ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L)
    (ht : 0 < t) (ht' : t ≤ 1) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    (hT : ‖T‖ ≤ H) (p r : Jet)
    (hp : (dtArguments q n t i y p).1 ∈ Ω) (hr : (dtArguments q n t i y r).1 ∈ Ω)
    (hp' : ‖p.2‖ ≤ M) (hr' : ‖r.2‖ ≤ M) :
    |dtResidual F q n t i y T p - dtResidual F q n t i y T r| ≤
      (3 * ((1 + M) * L) * (1 + 4 * H)) * ‖p - r‖ := by
  let Z := dtArguments q n t i y
  let W := Ω ×ˢ (closedBall (0 : E3) (1 + M) ∩ {v : E3 | ⟪n, v⟫ = 1})
  have hW (s : Jet) (hs : (Z s).1 ∈ Ω) (hs' : ‖s.2‖ ≤ M) : Z s ∈ W := by
    refine ⟨hs, mem_closedBall_zero_iff.mpr ((norm_sub_le _ _).trans ?_),
      dt_jet_position hn hi s⟩
    rw [hn, i.norm_map]
    exact add_le_add_right hs' _
  have hc (s : Jet) (hs : (Z s).1 ∈ Ω) : ContDiffAt ℝ 3 (Function.uncurry F) (Z s) :=
    dt_jet_regular hn hi hf hs
  obtain ⟨hP, hB⟩ := (slope_uniform_coefficients (1 + M) hn hh hf hU).2
    (Z p) (hW p hp hp') (Z r) (hW r hr hr')
  have hd := mul_le_mul_of_nonneg_left (dt_arguments_lipschitz q y i ht ht' hn p r)
    (show 0 ≤ 3 * ((1 + M) * L) by positivity)
  rw [(dt_residual_regular (hc p hp) T).2, (dt_residual_regular (hc r hr) T).2, mul_right_comm]
  exact dt_residual_sub_le (by positivity) i ht ht' hT (hP.trans hd) (hB.trans hd)

end RemovableSingularityLean.LocalGeometry
