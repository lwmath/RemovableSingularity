/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteHessian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform core with at least half the center curvature

§4. Normalize the center curvature to one. The Hessian at the
horizontal tangent point detects curvature in two unit directions.
Keep those directions fixed and use the small slope near the center.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The graph radius and the Hessian modulus determine the core before
choosing the surface, center frame and graph. -/
theorem mass_graph_core {s : ℝ} (hs : 0 < s) (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ c < s / 2 ∧
      ∀ {S : Set E3} {n : E3} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ},
        let G := fun x => i x + u x • n
        let P := i.toContinuousLinearMap.adjoint
        let H := fderiv ℝ (fderiv ℝ u)
        embedded_surface S → ‖n‖ = 1 → (∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w) →
        gapBaseCurvature S 0 = 1 → u 0 = 0 → fderiv ℝ u 0 = 0 →
        (∀ᶠ z in 𝓝 (0 : E3), z ∈ S → G (P z) = z) →
        (∀ y ∈ ball 0 s, ContDiffAt ℝ 2 u y ∧ G y ∈ S ∧ P (G y) = y ∧
          ∀ v w : Plane, ‖v‖ = 1 → ‖w‖ = 1 → |H y v w| ≤ 54) →
        (∀ y ∈ ball 0 (s / 2), ‖H y - H 0‖ ≤ C * Real.sqrt ‖y‖) →
        ∀ y ∈ closedBall 0 c, 1 / 2 ≤ gapBaseCurvature S (G y) := by
  have hh : ∀ᶠ c in 𝓝[>] (0 : ℝ), C * Real.sqrt c < 1 / 16 := by
    have h : ContinuousAt (fun c => C * Real.sqrt c) 0 :=
      continuousAt_const.mul Real.continuous_sqrt.continuousAt
    exact (h.eventually (gt_mem_nhds (by norm_num : C * Real.sqrt 0 < 1 / 16))).filter_mono
      nhdsWithin_le_nhds
  have ht : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c < 1 / 2000 ∧ c < s / 2 ∧
      C * Real.sqrt c < 1 / 16 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hs)),hh] with c hc hc₁ hcs hcC
    exact ⟨hc,hc₁,hcs,hcC⟩
  obtain ⟨c,hc₀,hsmall,hcs,hcC⟩ := ht.exists
  refine ⟨c,hc₀,by linarith,hcs,?_⟩
  intro S n i u G P H hS hn hi hk h0 hd hinv hg hosc y hy
  have hsub (x) (hx : x ∈ ball (0 : Plane) s) :
      ∀ᶠ z in 𝓝 x, G z ∈ S ∧ P (G z) = z :=
    (isOpen_ball.eventually_mem hx).mono fun z hz => ⟨(hg z hz).2.1,(hg z hz).2.2.1⟩
  have hz : (0 : Plane) ∈ ball 0 s := mem_ball_self hs
  obtain ⟨v,w,hv,hw,hh⟩ := white_hessian_center_strong hS hn hi (hg _ hz).1 h0 hd
    (hsub _ hz) hinv hk
  have hy₀ := mem_closedBall_zero_iff.mp hy
  have hy₁ : y ∈ ball (0 : Plane) (s / 2) := mem_ball_zero_iff.mpr (hy₀.trans_lt hcs)
  have hy₂ := ball_subset_ball (half_le_self hs.le) hy₁
  have hH (x) (hx : x ∈ ball (0 : Plane) s) : ‖H x‖ ≤ 54 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun b hb => ?_
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun d hd' => ?_
    rw [Real.norm_eq_abs]
    exact (hg x hx).2.2.2 b d hb hd'
  have hg' := (convex_ball (0 : Plane) s).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => ((hg x hx).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero) hH hz hy₂
  rw [hd,sub_zero,sub_zero] at hg'
  have hub := white_hessian_le_with_slope hS hn hi (hg y hy₂).1
    (show ‖fderiv ℝ u y‖ ≤ 1 / 32 by linarith) ((hsub _ hy₂).mono fun _ h => h.1) hv hw
  have hnorm : ‖H y - H 0‖ ≤ 1 / 16 := by
    refine (hosc y hy₁).trans ?_
    rcases le_total C 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _)).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy₀) h).trans hcC.le
  have hdiff := ((H y - H 0) v).le_of_opNorm_le ((H y - H 0).le_of_opNorm_le hnorm v) w
  rw [hv,hw,mul_one,mul_one,Real.norm_eq_abs] at hdiff
  change |H y v w - H 0 v w| ≤ 1 / 16 at hdiff
  change 2 / 3 ≤ |H 0 v w| at hh
  change |H y v w| ≤ (1 + 1 / 32) ^ 3 * gapBaseCurvature S (G y) at hub
  linarith only [hh,hub,hdiff,abs_sub_abs_le_abs_sub (H 0 v w) (H y v w),
    abs_sub_comm (H 0 v w) (H y v w)]

end RemovableSingularityLean.OneSidedCurvature
