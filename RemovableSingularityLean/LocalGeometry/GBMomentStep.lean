/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBMomentScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local moment improvement

A bound of size 2E on smaller disks yields a bound of size E on the
given disk as soon as E exceeds a threshold depending only on the
oscillation and the order of the moment. The high values use the
first bad scale with uniform ratio 1/8.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)


variable {F : Plane → ℝ} {a s K M E D : ℝ} {x : Plane} {n : ℕ}

private theorem graph_moment_local (hs : 0 < s) (hK : 0 < K) (hKM : 4 * M ≤ K)
    (hE : 4 * Real.pi * (K + M) ^ n ≤ E) (hE' : 0 ≤ E)
    (hD : 0 ≤ D) (hscale : 64 * 2 ^ (n - 1) * E ≤ D * K)
    (hc : ContinuousOn F (closedBall x (2 * s)))
    (ha : (∫ y in ball x (2 * s), |F y - a|) ≤ M * (2 * s) ^ 2)
    (hchild : ∀ z ∈ closedBall x s, ∀ t : ℝ, 0 < t → 8 * t ≤ s →
      ∃ b : ℝ, (∫ y in ball z (8 * t), |F y - b|) ≤ M * (8 * t) ^ 2 ∧
        (∫ y in ball z (4 * t), |F y - b| ^ n) ≤ 2 * E * (4 * t) ^ 2)
    {z : Plane} (hz : z ∈ closedBall x s) (hlarge : K ≤ |F z - a|) :
    ∃ t : ℝ, 0 < t ∧ t ≤ s ∧ ball z (4 * t) ⊆ ball x (2 * s) ∧
      (∫ y in ball z (4 * t), |F y - a| ^ n) ≤ ∫ y in ball z t, D * |F y - a| := by
  have hdist := mem_closedBall.mp hz
  have hsub : ball z s ⊆ ball x (2 * s) := ball_subset_ball' (by linarith)
  have hcont := (hc.sub (continuousOn_const (c := a))).abs
  have hi : IntegrableOn (fun y => |F y - a|) (ball x (2 * s)) :=
    (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hbase : (∫ y in ball z s, |F y - a|) ≤ K * s ^ 2 := by
    refine (setIntegral_mono_set hi (ae_of_all _ (fun y => abs_nonneg _))
      (ae_of_all _ hsub)).trans (ha.trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hKM (sq_nonneg s)]
  have hat := hcont.continuousAt (mem_of_superset (ball_mem_nhds z hs)
    (hsub.trans ball_subset_closedBall))
  obtain ⟨t, ht, ht', hbad, hgood⟩ :=
    graph_moment_scale hs hK hat (hi.mono_set hsub) hlarge hbase
  obtain ⟨b, hb, hb'⟩ := hchild z hz t ht ht'
  have hc' : ContinuousOn F (closedBall z (8 * t)) :=
    hc.mono (closedBall_subset_closedBall' (by linarith))
  have hi' : IntegrableOn F (ball z (8 * t)) :=
    (hc'.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hab := graph_moment_centers (by positivity) hi' hgood hb
  have hc'' : ContinuousOn F (closedBall z (4 * t)) :=
    hc'.mono (closedBall_subset_closedBall (by linarith))
  refine ⟨t, ht, by linarith, (ball_subset_ball (by linarith : 4 * t ≤ s)).trans hsub, ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ _ := graph_moment_translate (by positivity) hc'' hab hb'
    _ ≤ (64 * 2 ^ (n - 1) * E) * t ^ 2 := by
      have h : 2 * E + Real.pi * (K + M) ^ n ≤ 4 * E := by linarith only [hE, hE']
      have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ) ^ (n - 1) by positivity)
      linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (4 * t))]
    _ ≤ D * K * t ^ 2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbad hD

/-- Absorb the contribution of high values using smaller disks. -/
theorem graph_moment_step (hs : 0 < s) (hM : 0 ≤ M)
    (hK : K = 512 * 2 ^ (n - 1) * (M + 1)) (hE : 4 * Real.pi * (K + M) ^ n ≤ E)
    (hc : ContinuousOn F (closedBall x (2 * s)))
    (ha : (∫ y in ball x (2 * s), |F y - a|) ≤ M * (2 * s) ^ 2)
    (hchild : ∀ z ∈ closedBall x s, ∀ t : ℝ, 0 < t → 8 * t ≤ s →
      ∃ b : ℝ, (∫ y in ball z (8 * t), |F y - b|) ≤ M * (8 * t) ^ 2 ∧
        (∫ y in ball z (4 * t), |F y - b| ^ n) ≤ 2 * E * (4 * t) ^ 2) :
    (∫ y in ball x s, |F y - a| ^ n) ≤ E * s ^ 2 := by
  have hK0 : 0 < K := by rw [hK]; positivity
  have hKM : 4 * M ≤ K := by
    have h : (1 : ℝ) ≤ 2 ^ (n - 1) := one_le_pow₀ (by norm_num)
    linarith only [hK, hM, mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ M + 1)]
  have hE' := (show 0 ≤ 4 * Real.pi * (K + M) ^ n by positivity).trans hE
  let D := E / (8 * (M + 1))
  have hD : 0 ≤ D := by unfold D; positivity
  have hde : D * (8 * (M + 1)) = E :=
    div_mul_cancel₀ _ (by positivity : 8 * (M + 1) ≠ 0)
  have hscale : 64 * 2 ^ (n - 1) * E ≤ D * K := by
    rw [hK]
    linarith only [congrArg (fun y => 2 ^ (n - 1) * y) hde]
  let g := fun y => |F y - a| ^ n
  let A := closedBall x s ∩ (fun y => |F y - a|) ⁻¹' Ici K
  have hsub : closedBall x s ⊆ ball x (2 * s) := closedBall_subset_ball (by linarith)
  have hcont := (hc.sub (continuousOn_const (c := a))).abs
  have hclosed : IsClosed A :=
    (hcont.mono (hsub.trans ball_subset_closedBall)).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_Ici
  have hi : IntegrableOn g (ball x (2 * s)) :=
    ((hcont.pow n).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hj : IntegrableOn (fun y => D * |F y - a|) (ball x (2 * s)) :=
    ((hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall).const_mul D
  have hg (y) : 0 ≤ g y := pow_nonneg (abs_nonneg _) n
  have hhigh : (∫ y in A, g y) ≤ E / 2 * s ^ 2 := by
    have h := graph_integral_vitali_le
      ((isCompact_closedBall x s).of_isClosed_subset hclosed inter_subset_left) hg
      (fun y => mul_nonneg hD (abs_nonneg _)) hi hj
      (fun _ hz => graph_moment_local hs hK0 hKM hE hE' hD hscale hc ha hchild hz.1 hz.2)
    rw [integral_const_mul] at h
    refine h.trans ((mul_le_mul_of_nonneg_left ha hD).trans ?_)
    have hd : D * (4 * M) ≤ E / 2 := by linarith only [hde, hD]
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg s)]
  have hi' := hi.mono_set (ball_subset_closedBall.trans hsub)
  have hlo : (∫ y in ball x s \ A, g y) ≤ E / 2 * s ^ 2 := by
    have hge : ∀ y ∈ ball x s \ A, g y ≤ K ^ n := by
      intro y hy
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact le_of_not_ge (fun h => hy.2 ⟨ball_subset_closedBall hy.1, h⟩)
    have hconst : IntegrableOn (fun _ : Plane => K ^ n) (ball x s) :=
      integrableOn_const measure_ball_ne_top
    have hℓ := setIntegral_mono_on (hi'.mono_set sdiff_subset) (hconst.mono_set sdiff_subset)
      (measurableSet_ball.diff hclosed.measurableSet) hge
    refine hℓ.trans ((setIntegral_mono_set hconst (ae_of_all _ (fun _ => pow_nonneg hK0.le n))
      (ae_of_all _ sdiff_subset)).trans ?_)
    rw [setIntegral_const, graph_disk_area x hs, smul_eq_mul]
    have hpow := pow_le_pow_left₀ hK0.le (le_add_of_nonneg_right hM) n
    have hpk : Real.pi * K ^ n ≤ E / 2 := by
      linarith only [mul_le_mul_of_nonneg_left hpow Real.pi_pos.le, hE, hE']
    linarith only [mul_le_mul_of_nonneg_right hpk (sq_nonneg s)]
  have hhi := setIntegral_mono_set (hi.mono_set (inter_subset_left.trans hsub : A ⊆ _))
    (ae_of_all _ hg) (ae_of_all _ (inter_subset_right : ball x s ∩ A ⊆ _))
  change (∫ y in ball x s, g y) ≤ _
  rw [← integral_inter_add_sdiff hclosed.measurableSet hi']
  linarith only [hhi, hhigh, hlo]

end RemovableSingularityLean.LocalGeometry
