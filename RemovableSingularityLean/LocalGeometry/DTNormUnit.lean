/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTNormBase
import RemovableSingularityLean.LocalGeometry.DTNormLp
import RemovableSingularityLean.LocalGeometry.GBZygmund
import RemovableSingularityLean.LocalGeometry.GBMomentElliptic
import RemovableSingularityLean.LocalGeometry.GBWeakHolder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-!
# Normalized sheet estimates

§2. At unit height scale a Lipschitz principal part and
bounded right side give gradient second differences on an intermediate
disk. They yield both Hölder bounds for the gradient and all finite
Hessian moments without differentiating the right side.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private theorem dt_norm_linear {T : E →L[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, |T (e i)| ≤ M) : ‖T‖ ≤ 2 * M := by
  refine T.opNorm_le_bound (by positivity) fun x => ?_
  conv_lhs => rw [← (e).sum_repr x, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖x‖ * M) ?_).trans ?_)
  · intro i _
    rw [map_smul, norm_smul, EuclideanSpace.basisFun_repr, Real.norm_eq_abs (T _)]
    exact mul_le_mul (PiLp.norm_apply_le x i) (h i) (abs_nonneg _) (norm_nonneg _)
  · rw [Fin.sum_univ_two, ← two_mul, mul_comm ‖x‖, ← mul_assoc]

theorem dt_norm_unit {r R ν K p γ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hν : 0 < ν) (hK : 0 < K) (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : E → Mat) (v : E → ℝ),
      (∀ y ∈ ball (0 : E) R, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball 0 R, |v y| ≤ K ∧ ‖D v y‖ ≤ K) →
      (∀ y ∈ ball 0 R, ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ K) →
      (∀ y ∈ ball 0 R, ∀ z : E, ν * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * z i * z j) →
      (∀ y ∈ ball 0 R, |∑ i, ∑ j, A y i j * D (D v) y (e i) (e j)| ≤ K) →
      (∀ y ∈ ball 0 R, ∀ z ∈ ball 0 R, ∀ i j, |A y i j - A z i j| ≤ K * dist y z) →
      dtNormBound v r p γ C := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  obtain ⟨n, hn⟩ := exists_nat_gt p
  obtain ⟨M, d, hM, hd, hz⟩ := graph_zygmund (hr.trans hrs) hsR hν hK
  obtain ⟨J, _, hm⟩ := graphbound_moment_of_zygmund hr hrs hν hK hM.le hd n
  obtain ⟨H, hH, hh⟩ := exists_holder_bound_of_zygmund E hrs hd hK.le hM.le hγ hγ'
  let μ := volume.restrict (ball (0 : E) r)
  let q := ENNReal.ofReal p
  let V := lpNorm (fun _ : E => K) q μ
  let W := J ^ (n : ℝ)⁻¹ * μ.real univ ^ (1 / p - 1 / (n : ℝ))
  let C := max (max K (2 * H)) (max V W)
  have hk : K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hh' : 2 * H ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hv : V ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hw : W ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hK.trans_le hk,?_⟩
  intro A v hc hb ha he hf hl
  have hs : ball (0 : E) s ⊆ ball 0 R := ball_subset_ball hsR.le
  have hr' : ball (0 : E) r ⊆ ball 0 R := ball_subset_ball hrR.le
  have hD (x) (hx : x ∈ ball (0 : E) R) (i) : |D v x (e i)| ≤ K := by
    have h := (D v x).le_of_opNorm_le (hb x hx).2 (e i)
    rwa [Real.norm_eq_abs, (e).orthonormal.1 i, mul_one] at h
  have hZ := hz A v hc (fun x hx => (hb x hx).2) ha he hf hl
  have hJ := hm A v (fun y hy => hc y (hs hy)) (fun y hy => (hb y (hs hy)).2)
    (fun y hy i j => (ha y (hs hy) i j).2) (fun y hy => he y (hs hy))
    (fun y hy => hf y (hs hy)) (fun y hy z hz' => hl y (hs hy) z (hs hz')) hZ
  obtain ⟨h₀,h₀'⟩ := dt_lp_bounded (f := v) q
    (fun x hx => (hc x (hr' hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hb x (hr' hx)).1)
  refine ⟨fun x hx => ⟨(hb x (hr' hx)).1.trans hk, (hb x (hr' hx)).2.trans hk⟩,
    ?_, h₀, h₀'.trans hv, ?_⟩
  · intro x hx y hy
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg dist_nonneg _))
    rw [mul_assoc]
    apply dt_norm_linear (by positivity)
    intro i
    exact hh (fun z => D v z (e i)) (fun z hz' => hD z (hs hz') i)
      (fun z hz' u hu _ _ => hZ i z hz' u hu) x hx y hy
  · intro i j P T
    have hP : ContinuousOn P (ball 0 r) := fun x hx =>
      (((hc x (hr' hx)).fderiv_right (m := 1) (by decide)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
    have hT : ContinuousOn T (closedBall 0 r) := by
      intro x hx
      have h := (hc x (closedBall_subset_ball hrR hx)).fderiv_right (m := 1) (by decide)
      exact (((h.fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
        continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
    obtain ⟨h₁,h₁'⟩ := dt_lp_bounded q hP (fun x hx => hD x (hr' hx) j)
    obtain ⟨h₂,h₂'⟩ := dt_lp_moment (zero_lt_one.trans hp) hn.le hT (hJ i j)
    exact ⟨h₁,h₁'.trans hv,h₂,h₂'.trans hw⟩

end RemovableSingularityLean.LocalGeometry
