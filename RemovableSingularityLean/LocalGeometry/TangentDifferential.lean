/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentFlowRadial
public import RemovableSingularityLean.LocalGeometry.TangentExp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Abel

/-!
# The differential and injectivity radius on a tangent graph

§2. On every smaller velocity ball, comparison of two geodesics
bounds the Lipschitz norm of the error from the identity. Shrinking
that ball to the norm of the initial velocity gives a quadratic
differential estimate, including at the origin.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open Metric
open scoped NNReal

variable {u : E → ℝ} {H R : ℝ} {z : E → ℝ → E × E}
local notation "B" => ball (0 : E) R
local notation "I" => Icc (0 : ℝ) 1

/-- Operator norm error in tangent coordinates at each velocity. -/
theorem norm_fderiv_graph_exp_sub_id_le (hu : ContDiffOn ℝ 2 u B)
    (h0 : fderiv ℝ u 0 = 0) (hH : 0 ≤ H) (hh : ∀ a ∈ B, ‖fderiv ℝ (fderiv ℝ u) a‖ ≤ H)
    (hs : R * H ≤ 1 / 4)
    (hz : ∀ v ∈ B, z v 0 = (0, v) ∧ IsIntegralCurveOn (z v) (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (z v s).1 ∈ B)
    (hc : ContDiffOn ℝ 1 (fun v => (z v 1).1) B) {v : E} (hv : v ∈ B) :
    ‖fderiv ℝ (fun w => (z w 1).1) v - ContinuousLinearMap.id ℝ E‖ ≤ 10 * (‖v‖ * H) ^ 2 := by
  let e := fun w => (z w 1).1
  have hd : DifferentiableAt ℝ e v :=
    hc.differentiableOn_one.differentiableAt (isOpen_ball.mem_nhds hv)
  rw [← (hd.hasFDerivAt.sub (hasFDerivAt_id v)).fderiv]
  have hlim : Tendsto (fun r : ℝ => 10 * (r * H) ^ 2) (𝓝[>] ‖v‖) (𝓝 (10 * (‖v‖ * H) ^ 2)) :=
    (continuous_const.mul ((continuous_id.mul continuous_const).pow 2)).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (mem_ball_zero_iff.mp hv)] with r hr
  have hsmall := (mul_le_mul_of_nonneg_right hr.2.le hH).trans hs
  have hb : ball (0 : E) r ⊆ B := ball_subset_ball hr.2.le
  let A : ℝ≥0 := ⟨10 * (r * H) ^ 2, by positivity⟩
  have hl : LipschitzOnWith A (e - id) (ball (0 : E) r) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro a ha b hb'
    change ‖e a - a - (e b - b)‖ ≤ _
    rw [show e a - a - (e b - b) = (e a - e b) - (a - b) by abel]
    exact norm_sub_graph_exp_sub_le hu h0 hh hsmall (mem_ball_zero_iff.mp ha).le
      (mem_ball_zero_iff.mp hb').le (hz a (hb ha)) (hz b (hb hb'))
  exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hr.1)) hl

/-- A single C¹ phase flow with injective time-one position map on
the entire indicated disk. The endpoint map differentiates to the
identity at zero and takes each initial radial direction to velocity. -/
theorem exists_injective_tangent_exp (hd : Module.finrank ℝ E = 2)
    (hR : 0 < R) (hu : ContDiffOn ℝ 2 u B) (h0 : fderiv ℝ u 0 = 0)
    (hH : 0 ≤ H) (hh : ∀ a ∈ B, ‖fderiv ℝ (fderiv ℝ u) a‖ ≤ H) (hs : R * H ≤ 1 / 4) :
    ∃ z : E → ℝ → E × E,
      (∀ v ∈ B, z v 0 = (0, v) ∧ IsIntegralCurveOn (z v) (fun _ => graphSpray u) I ∧
        ∀ s ∈ I, (z v s).1 ∈ B) ∧
      ContDiffOn ℝ 1 (Function.uncurry z) (B ×ˢ I) ∧
      ContDiffOn ℝ 1 (fun v => (z v 1).1) B ∧
      InjOn (fun v => (z v 1).1) B ∧
      HasFDerivAt (fun v => (z v 1).1) (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ v ∈ B, ∀ t ∈ I, fderiv ℝ (fun w => (z w 1).1) (t • v) v = (z v t).2) ∧
      ∀ v ∈ B, ‖fderiv ℝ (fun w => (z w 1).1) v - ContinuousLinearMap.id ℝ E‖ ≤
        10 * (‖v‖ * H) ^ 2 := by
  obtain ⟨z, hz, hc⟩ := exists_tangent_graph_flow hd hu h0
  exact ⟨z, hz, contDiffOn_tangent_graph_flow hd hu hz, hc, injOn_graph_exp hu h0 hh hs hz,
    hasFDerivAt_tangent_graph_flow_zero hd hR hu hz hc,
    fun _ hv _ ht => fderiv_tangent_graph_flow_smul hd hu hz hc hv ht,
    fun _ hv => norm_fderiv_graph_exp_sub_id_le hu h0 hH hh hs hz hc hv⟩

end RemovableSingularityLean.LocalGeometry
