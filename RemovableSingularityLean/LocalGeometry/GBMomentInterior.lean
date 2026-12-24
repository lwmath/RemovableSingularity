/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBMomentStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local centered moments of bounded mean oscillation

For the estimates at §2, apply the moment improvement
repeatedly. Continuity on a compact disk gives the initial bound, which
disappears from the conclusion after descending through powers of two.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)


variable {F : Plane → ℝ} {a s d M : ℝ} {x : Plane} {n : ℕ}

private theorem graph_moment_initial {Ω : Set Plane} (hc : ContinuousOn F Ω)
    {B : ℝ} (hb : ∀ y ∈ Ω, ‖F y‖ ≤ B)
    (hs : 0 < s) (hsub : closedBall x (2 * s) ⊆ Ω)
    (ha : (∫ y in ball x (2 * s), |F y - a|) ≤ M * (2 * s) ^ 2) :
    (∫ y in ball x s, |F y - a| ^ n) ≤ Real.pi * (B + (M + Real.pi * B)) ^ n * s ^ 2 := by
  have hc' := hc.mono hsub
  have hi : IntegrableOn F (ball x (2 * s)) :=
    (hc'.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h0 : (∫ y in ball x (2 * s), |F y - 0|) ≤ Real.pi * B * (2 * s) ^ 2 := by
    simp only [sub_zero]
    have h := setIntegral_mono_on hi.abs (integrableOn_const (C := B) measure_ball_ne_top)
      measurableSet_ball (fun y hy => by
        simpa [Real.norm_eq_abs] using hb y (hsub (ball_subset_closedBall hy)))
    rw [setIntegral_const, graph_disk_area _ (by positivity), smul_eq_mul] at h
    linarith only [h]
  have ha' := graph_moment_centers (by positivity) hi ha h0
  rw [sub_zero] at ha'
  have hss : ball x s ⊆ closedBall x (2 * s) :=
    (ball_subset_ball (by linarith : s ≤ 2 * s)).trans ball_subset_closedBall
  have hpow : IntegrableOn (fun y => |F y - a| ^ n) (ball x s) :=
    (((hc'.sub continuousOn_const).abs.pow n).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hss
  have h : ∀ y ∈ ball x s, |F y - a| ^ n ≤ (B + (M + Real.pi * B)) ^ n := by
    intro y hy
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hB := hb y (hsub (hss hy))
    rw [Real.norm_eq_abs] at hB
    exact (abs_sub _ _).trans (add_le_add hB ha')
  have h' := setIntegral_mono_on hpow (integrableOn_const measure_ball_ne_top)
    measurableSet_ball h
  rw [setIntegral_const, graph_disk_area _ hs, smul_eq_mul] at h'
  linarith only [h']

/-- The order of the moment and the bound on mean oscillation suffice
to control centered moments on disks whose doubles remain inside. -/
theorem graph_centered_moment_bound (hM : 0 ≤ M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set Plane) (d : ℝ) (F : Plane → ℝ), IsCompact Ω →
      ContinuousOn F Ω →
      (∀ x : Plane, ∀ s : ℝ, 0 < s → s ≤ d → closedBall x s ⊆ Ω →
        ∃ a : ℝ, (∫ y in ball x s, |F y - a|) ≤ M * s ^ 2) →
      ∀ (x : Plane) (s a : ℝ), 0 < s → 2 * s ≤ d → closedBall x (2 * s) ⊆ Ω →
        (∫ y in ball x (2 * s), |F y - a|) ≤ M * (2 * s) ^ 2 →
        (∫ y in ball x s, |F y - a| ^ n) ≤ C * s ^ 2 := by
  let K := (512 : ℝ) * 2 ^ (n - 1) * (M + 1)
  let C := 4 * Real.pi * (K + M) ^ n
  have hC : 0 < C := by unfold C K; positivity
  refine ⟨C, hC.le, ?_⟩
  intro Ω d F hΩ hc hosc
  let P := fun E : ℝ =>
    ∀ (x : Plane) (s a : ℝ), 0 < s → 2 * s ≤ d → closedBall x (2 * s) ⊆ Ω →
      (∫ y in ball x (2 * s), |F y - a|) ≤ M * (2 * s) ^ 2 →
      (∫ y in ball x s, |F y - a| ^ n) ≤ E * s ^ 2
  have himp (E : ℝ) (hE : C ≤ E) (h : P (2 * E)) : P E := by
    intro x s a hs hd hsub ha
    refine graph_moment_step hs hM (K := K) rfl hE (hc.mono hsub) ha ?_
    intro z hz t ht ht'
    have hdist := mem_closedBall.mp hz
    have hz' : closedBall z (8 * t) ⊆ Ω :=
      (closedBall_subset_closedBall' (by linarith : 8 * t + dist z x ≤ 2 * s)).trans hsub
    obtain ⟨b, hb⟩ := hosc z (8 * t) (by positivity) (by linarith) hz'
    refine ⟨b, hb, h z (4 * t) b (by positivity) (by linarith) ?_ ?_⟩
    · rwa [show 2 * (4 * t) = 8 * t by ring]
    · rwa [show 2 * (4 * t) = 8 * t by ring]
  obtain ⟨B, hb⟩ := hΩ.exists_bound_of_continuousOn hc
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt
    (Real.pi * (B + (M + Real.pi * B)) ^ n / C) (by norm_num : (1 : ℝ) < 2)
  have hstart : P (2 ^ j * C) := by
    intro x s a hs _ hsub ha
    exact (graph_moment_initial hc hb hs hsub ha).trans
      (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hC).mp hj).le (sq_nonneg _))
  have hdesc (i : ℕ) : P (2 ^ i * C) → P C := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      apply ih
      apply himp _ (le_mul_of_one_le_left hC.le (one_le_pow₀ (by norm_num)))
      rwa [show (2 : ℝ) * (2 ^ i * C) = 2 ^ (i + 1) * C by ring]
  exact hdesc j hstart

end RemovableSingularityLean.LocalGeometry
