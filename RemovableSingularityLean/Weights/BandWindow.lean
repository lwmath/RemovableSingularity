/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialWeight
public import RemovableSingularityLean.RemovalCriteria.GrowthWulff
import Mathlib.Tactic.Linarith

/-!
# A fixed finite-area window for lifting paths

§6. Use the power estimate before taking the band
limit. All centers and their comparison balls then fit in one
compact coordinate ball of finite surface area.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "E" => ENNReal.ofReal

open LocalGeometry
open scoped RealInnerProductSpace ContDiff
local notation "K" => closedBall (0 : E3) 1

theorem band_window {F : E3 → E3 → ℝ} {S : Set E3} {l : ℝ} (hl : 0 < l)
    (hf : ∀ y ∈ K, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hh : ∀ y ∈ K, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hb : ∀ y ∈ K, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hell : ∀ y ∈ K, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hp : proper_in S P₀) (hstat : stationary F S P₀) :
    ∃ k : Set E3, IsCompact k ∧ k ⊆ K ∧ μ (S ∩ k) < ⊤ ∧
      ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k := by
  obtain ⟨_,_,_,_,h⟩ := growth_wulff hl hf hh hb hell hs hp hstat
  obtain ⟨r,hr,h₁,harea,_⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (((gt_mem_nhds zero_lt_one : ∀ᶠ r : ℝ in 𝓝 0, r < 1).filter_mono nhdsWithin_le_nhds).and h)).exists
  have hr' : 0 < r := hr
  let k := closedBall (0 : E3) (r/2)
  have hk : k ⊆ ball (0:E3) 1 := closedBall_subset_ball (by linarith only [h₁,hr'])
  refine ⟨k,isCompact_closedBall _ _,hk.trans ball_subset_closedBall,?_,?_⟩
  · rw [Measure.restrict_apply (isOpen_ball.sdiff isClosed_singleton).measurableSet] at harea
    refine (measure_mono ?_).trans_lt harea
    exact fun _ hx => ⟨⟨closedBall_subset_ball (half_lt_self hr') hx.2,(hp.1 hx.1).2⟩,hx.1⟩
  filter_upwards [eventually_ge_atTop (-2 * log (r/4))] with M hM
  intro x hx y hy
  have hx' : ‖x‖ ≤ r/4 := by
    apply (log_le_log_iff hx.1 (by positivity)).mp
    have H := hx.2.1
    unfold logRadius at H
    linarith only [H,hM]
  have hd := mem_closedBall.mp hy
  have hyk : y ∈ k := by
    apply mem_closedBall_zero_iff.mpr
    rw [dist_eq_norm] at hd
    linarith only [norm_le_norm_sub_add y x,hd,hx',hr']
  refine ⟨⟨hk hyk,?_⟩,hyk⟩
  rintro (rfl : y = 0)
  rw [dist_zero_left] at hd
  linarith only [hx.1,hd]

end RemovableSingularityLean.Weights
