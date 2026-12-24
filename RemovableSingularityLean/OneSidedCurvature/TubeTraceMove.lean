/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
import RemovableSingularityLean.LocalGeometry.JOEstimates
import RemovableSingularityLean.OneSidedCurvature.TubeTaylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Comparing the coefficients in the trace equation

§4. For aligned unit normals the segment in the two
variables stays in a compact subset of the smooth locus. One bound
for the third derivative controls both coefficients along this segment.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry
open scoped RealInnerProductSpace ContDiff

theorem tube_trace_move_uniform {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ x ∈ ball (0 : E3) 1, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) →
      tubeChordBounds F J₀ → ∀ {x y n N : E3},
      x ∈ closedBall 0 (1 / 2) → y ∈ closedBall 0 (1 / 2) →
      ‖n‖ = 1 → ‖N‖ = 1 → 0 ≤ ⟪n,N⟫ →
      |joH F (x,n) - joH F (y,N)| ≤ C * (‖x - y‖ + ‖n - N‖) ∧
      ∀ v w : E3, |joP F (x,n) v w - joP F (y,N) v w| ≤
        C * (‖x - y‖ + ‖n - N‖) * ‖v‖ * ‖w‖ := by
  refine ⟨3 * J₀,by positivity,?_⟩
  intro F hf hjet x y n N hx hy hn hN ha
  let T := closedBall (0 : E3) (1 / 2) ×ˢ {v : E3 | ‖v‖ ∈ Icc (1 / 2 : ℝ) 1}
  have hg (p) (hp : p ∈ T) : ContDiffAt ℝ 3 (Function.uncurry F) p :=
    hf p.1 (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hp.1) p.2
      (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hp.2.1))
  have h₃ (p) (hp : p ∈ T) : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) p‖ ≤ J₀ :=
    (hjet p.1 hp.1 p.2 hp.2).2.2
  have hH (p) (hp : p ∈ T) : ‖fderiv ℝ (joH F) p‖ ≤ 3 * J₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => ?_
    rw [Real.norm_eq_abs,mul_assoc]
    exact joH_deriv_bound (hg p hp) (h₃ p hp) d
  have hs : segment ℝ (y,N) (x,n) ⊆ T := by
    rintro _ ⟨a,b,ha',hb,hab,rfl⟩
    have hz := tube_chord hN hn (by rwa [real_inner_comm])
      (show a • N + b • n ∈ segment ℝ N n from ⟨a,b,ha',hb,hab,rfl⟩)
    exact ⟨convex_closedBall (0 : E3) (1 / 2) hy hx ha' hb hab,hz⟩
  have hc : Convex ℝ (segment ℝ (y,N) (x,n)) := convex_segment _ _
  have hb : ‖(x,n) - (y,N)‖ ≤ ‖x - y‖ + ‖n - N‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  constructor
  · rw [← Real.norm_eq_abs]
    exact (hc.norm_image_sub_le_of_norm_fderiv_le (f := joH F)
      (fun p hp => joH_diff (hg p (hs hp))) (fun p hp => hH p (hs hp))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
        (mul_le_mul_of_nonneg_left hb (by positivity))
  intro v w
  let P := fun p => joP F p v w
  have hP (p) (hp : p ∈ T) :
      DifferentiableAt ℝ P p ∧ ‖fderiv ℝ P p‖ ≤ J₀ * ‖v‖ * ‖w‖ := by
    have hu := ((joP_diff (hg p hp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const v p)).clm_apply (hasFDerivAt_const w p)
    refine ⟨hu.differentiableAt,?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => ?_
    unfold P
    rw [hu.fderiv,Real.norm_eq_abs]
    have h := joP_deriv_bound (hg p hp) (h₃ p hp) d v w
    simpa using h.trans_eq (show J₀ * ‖d‖ * ‖v‖ * ‖w‖ = J₀ * ‖v‖ * ‖w‖ * ‖d‖ by ring)
  rw [← Real.norm_eq_abs]
  refine (hc.norm_image_sub_le_of_norm_fderiv_le (f := P)
    (fun p hp => (hP p (hs hp)).1) (fun p hp => (hP p (hs hp)).2)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans ?_
  rw [show 3 * J₀ * (‖x - y‖ + ‖n - N‖) * ‖v‖ * ‖w‖ =
    3 * (J₀ * ‖v‖ * ‖w‖) * (‖x - y‖ + ‖n - N‖) by ring]
  exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num)) hb
    (norm_nonneg _) (by positivity)

theorem tube_trace_move {F : E3 → E3 → ℝ}
    (hf : ∀ x ∈ ball (0 : E3) 1, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y n N : E3},
      x ∈ closedBall 0 (1 / 2) → y ∈ closedBall 0 (1 / 2) →
      ‖n‖ = 1 → ‖N‖ = 1 → 0 ≤ ⟪n,N⟫ →
      |joH F (x,n) - joH F (y,N)| ≤ C * (‖x - y‖ + ‖n - N‖) ∧
      ∀ v w : E3, |joP F (x,n) v w - joP F (y,N) v w| ≤
        C * (‖x - y‖ + ‖n - N‖) * ‖v‖ * ‖w‖ := by
  obtain ⟨J₀,hJ₀,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := tube_trace_move_uniform hJ₀
  exact ⟨C,hC,h hf hjet⟩

end RemovableSingularityLean.OneSidedCurvature
