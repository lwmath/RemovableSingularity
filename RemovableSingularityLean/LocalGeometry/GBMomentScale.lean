/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBMomentCover
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changes of center and selection of the first bad scale

The stopping rule for the local moment estimate uses unnormalized
integrals on two-dimensional disks. The centers used to control the
oscillation can be arbitrary real constants, not necessarily averages.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)


variable {F : Plane → ℝ} {a b s K M E : ℝ} {x : Plane} {n : ℕ}

theorem graph_disk_area (x : Plane) {s : ℝ} (hs : 0 < s) :
    volume.real (ball x s) = s ^ 2 * Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- At each point where the threshold is attained there is a first bad
disk in the sequence with ratio 1/8. -/
theorem graph_moment_scale {g : Plane → ℝ} (hs : 0 < s) (hK : 0 < K)
    (hc : ContinuousAt g x) (hi : IntegrableOn g (ball x s))
    (hlarge : K ≤ g x) (hbase : (∫ y in ball x s, g y) ≤ K * s ^ 2) :
    ∃ t : ℝ, 0 < t ∧ 8 * t ≤ s ∧ K * t ^ 2 ≤ (∫ y in ball x t, g y) ∧
      (∫ y in ball x (8 * t), g y) ≤ K * (8 * t) ^ 2 := by
  by_contra! h
  have hall (j : ℕ) : (∫ y in ball x (s * (1 / 8) ^ j), g y) ≤ K * (s * (1 / 8) ^ j) ^ 2 := by
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      have he : 8 * (s * (1 / 8) ^ (j + 1)) = s * (1 / 8) ^ j := by ring
      have hj : (1 / 8 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hd := mul_le_mul_of_nonneg_left hj hs.le
      apply le_of_not_gt
      intro hbad
      have hh := h _ (by positivity) (by rw [he]; linarith) hbad.le
      rw [he] at hh
      exact hh.not_ge ih
  obtain ⟨ε, hε, hsmall⟩ :=
    eventually_nhds_iff_ball.mp (hc.eventually (lt_mem_nhds (by linarith : K / 2 < g x)))
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hε hs) (by norm_num : (1 / 8 : ℝ) < 1)
  let t := s * (1 / 8 : ℝ) ^ j
  have ht : 0 < t := by unfold t; positivity
  have htε : t < ε := by simpa [t, mul_comm] using (lt_div_iff₀ hs).mp hj
  have hts : t ≤ s := mul_le_of_le_one_right hs.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hl := setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_ne_top
    (fun y hy => (hsmall y (ball_subset_ball htε.le hy)).le) (hi.mono_set (ball_subset_ball hts))
  rw [graph_disk_area x ht] at hl
  have hπ : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hlt : K * t ^ 2 < (K / 2) * (t ^ 2 * Real.pi) := by
    nlinarith only [mul_lt_mul_of_pos_left hπ (show 0 < K * t ^ 2 by positivity)]
  exact hlt.not_ge (hl.trans (hall j))

/-- Control the change in centers by comparing two first moments. -/
theorem graph_moment_centers (hs : 0 < s) (hi : IntegrableOn F (ball x s))
    (ha : (∫ y in ball x s, |F y - a|) ≤ K * s ^ 2)
    (hb : (∫ y in ball x s, |F y - b|) ≤ M * s ^ 2) :
    |a - b| ≤ K + M := by
  have hi' : ∀ c : ℝ, IntegrableOn (fun y => |F y - c|) (ball x s) :=
    fun c => (hi.sub (integrableOn_const measure_ball_ne_top)).abs
  have h := setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_ne_top
    (fun y _ => show |a - b| ≤ |F y - a| + |F y - b| by
      rw [abs_sub_comm (F y) a]
      exact abs_sub_le _ _ _) ((hi' a).add (hi' b))
  rw [graph_disk_area x hs, integral_add (hi' a) (hi' b)] at h
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  apply le_of_mul_le_mul_right _ (show 0 < s ^ 2 by positivity)
  have he := mul_le_mul_of_nonneg_left hπ (show 0 ≤ |a - b| * s ^ 2 by positivity)
  linarith only [he, h, ha, hb]

/-- Transfer a centered moment to a different scalar center. -/
theorem graph_moment_translate (hs : 0 < s) (hc : ContinuousOn F (closedBall x s))
    (hc' : |a - b| ≤ K)
    (hb : (∫ y in ball x s, |F y - b| ^ n) ≤ E * s ^ 2) :
    (∫ y in ball x s, |F y - a| ^ n) ≤ 2 ^ (n - 1) * (E + Real.pi * K ^ n) * s ^ 2 := by
  have hi (c : ℝ) : IntegrableOn (fun y => |F y - c| ^ n) (ball x s) :=
    ((((hc.sub continuousOn_const).abs.pow n).integrableOn_compact
      (isCompact_closedBall _ _))).mono_set ball_subset_closedBall
  have hk : IntegrableOn (fun _ : Plane => K ^ n) (ball x s) :=
    integrableOn_const measure_ball_ne_top
  have hK := (abs_nonneg _).trans hc'
  calc
    _ ≤ ∫ y in ball x s, (2 : ℝ) ^ (n - 1) * (|F y - b| ^ n + K ^ n) := by
      apply setIntegral_mono_on (hi a) (((hi b).add hk).const_mul _) measurableSet_ball
      intro y _
      change |F y - a| ^ n ≤ (2 : ℝ) ^ (n - 1) * (|F y - b| ^ n + K ^ n)
      apply le_trans _ (add_pow_le (abs_nonneg _) hK n)
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_sub_comm] at hc'
      exact (abs_sub_le (F y) b a).trans (add_le_add le_rfl hc')
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (hi b) hk, setIntegral_const, graph_disk_area x hs,
        smul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (2 : ℝ) ^ (n - 1) by positivity)]

end RemovableSingularityLean.LocalGeometry
