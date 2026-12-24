/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compact rescaled windows along the boundary trace

§3. Around every point at distance between r and 2r from the
puncture, rescale by r. The closed half-ball stays at distance at least
r/2 from the puncture in original coordinates. Properness and curvature
decay therefore give a compact surface window with uniform curvature.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set LocalGeometry

/-- All centers on the band admit the same rescaled half-ball for the
local graph estimate. -/
theorem white_trace_window {S : Set E3} (hs : embedded_surface S)
    (hp : proper_in S (ball (0 : E3) 1 \ {0}))
    (hd : Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 / 4 ∧
      ∀ p ∈ S, r ≤ ‖p‖ → ‖p‖ ≤ 2 * r →
        let α := fun y : E3 => p + r • y
        let T := α ⁻¹' S
        let W := T ∩ closedBall (0 : E3) (1 / 2)
        ‖p‖ < 1 / 4 ∧ embedded_surface T ∧ (0 : E3) ∈ T ∧ IsCompact W ∧
          ∀ x ∈ W, gapBaseCurvature T x ≤ 2 ∧ α x ∈ ball (0 : E3) 1 := by
  obtain ⟨δ, hδ, hcurv⟩ := Metric.mem_nhdsWithin_iff.mp
    (hd.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hδ (by norm_num : (0 : ℝ) < 3)))]
    with r hr hr' hrδ
  change 0 < r at hr
  refine ⟨hr, by linarith only [hr'], ?_⟩
  intro p hps hl hu α T W
  have hband (x : E3) (hx : x ∈ closedBall (0 : E3) (1 / 2)) :
      r / 2 ≤ ‖α x‖ ∧ ‖α x‖ < δ ∧ α x ∈ ball (0 : E3) 1 := by
    have h : |‖α x‖ - ‖p‖| ≤ r * (1 / 2) := by
      apply (abs_norm_sub_norm_le (α x) p).trans
      unfold α
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hr.le
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    exact ⟨by linarith only [h₁, hl], by linarith only [h₂, hu, hrδ, hr],
      mem_ball_zero_iff.mpr (by linarith only [h₂, hu, hr'])⟩
  refine ⟨by linarith only [hr', hu], embedded_surface_dilation hr hs, ?_, ?_, ?_⟩
  · change p + r • (0 : E3) ∈ S
    rwa [smul_zero, add_zero]
  · have hc : Continuous α := continuous_const.add (continuous_id.const_smul r)
    refine hp.isCompact_preimage_inter (isCompact_closedBall _ _) hc.continuousOn ?_
    intro x hx
    obtain ⟨hlo, _, hb⟩ := hband x hx
    exact ⟨hb, norm_pos_iff.mp ((half_pos hr).trans_le hlo)⟩
  · intro x hx
    obtain ⟨hlo, hsmall, hb⟩ := hband x hx.2
    have h : ‖α x‖ * gapBaseCurvature S (α x) < 1 :=
      hcurv ⟨mem_ball_zero_iff.mpr hsmall, hx.1⟩
    have h' := mul_le_mul_of_nonneg_right hlo (gapBaseCurvature_nonneg S (α x))
    have he : gapBaseCurvature T x = r * gapBaseCurvature S (α x) :=
      gapBaseCurvature_dilation (p := p) (x := x) hr hs hx.1
    exact ⟨he.trans_le (by linarith only [h, h']), hb⟩

end RemovableSingularityLean.RemovalCriteria
