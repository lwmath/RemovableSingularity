/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import Mathlib.Tactic.NormNum
import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear tilt bound for the height flux

§4. Bound the principal part by the height gradient
and use that the tilt is at most one for the quadratic remainder.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

theorem tube_flux_size_uniform {l : ℝ} (hl : 0 < l) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n) →
      (∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) →
      (∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z)) →
      tubeChordBounds F L →
    ∀ {S : Set E3} {g w : E3 → ℝ} {e x : E3},
      embedded_surface S → x ∈ S → x ∈ closedBall 0 (1 / 2) → defines_surface_at 2 g S x →
      ‖e‖ = 1 → (∀ y ∈ S, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ S, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      let h := graphHeight e w
      let n := gapLocalNormal g x
      ‖tubeFlux (F x) ‖gradient h x‖ (leafNormal h x) n‖ ≤ C * tubeTilt S e w x := by
  obtain ⟨C,hC,hq⟩ := tube_flux_estimate_uniform hl hL
  refine ⟨C + 2 * L,by positivity,?_⟩
  intro F hb hh hf hjet S g w e x hs hx hxb hg he hw hd h n
  let v := gapBaseGradient S h x
  let f := tubeTilt S e w x
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have hx₀ : x ∈ ball (0 : E3) 1 := closedBall_subset_ball (by norm_num) hxb
  have h₃ := hf x hx₀ n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hj : ‖joP F (x,n) v‖ ≤ L * ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro z
    rw [Real.norm_eq_abs]
    exact joP_bound h₃ (hjet x hxb n (by rw [hn]; constructor <;> norm_num)).2.1 v z
  obtain ⟨_,h₁,_,hv⟩ := weight_tilt hs he hw hd 0
  have hv' : ‖v‖ ≤ 2 * f := by simpa [v,f,h] using hv x hx
  have ht := h₁ x hx
  let Y := (toDual ℝ E3).symm (joP F (x,n) v)
  have hy : ‖Y‖ ≤ L * (2 * f) := ((toDual ℝ E3).symm.norm_map _).trans_le
    (hj.trans (mul_le_mul_of_nonneg_left hv' hL.le))
  refine (norm_le_norm_sub_add _ Y).trans ?_
  have hsq : f ^ 2 ≤ f := by rw [sq]; exact mul_le_of_le_one_left ht.1 ht.2
  exact (add_le_add ((hq hb hh hf hjet hs hx hxb hg he (hw x hx) (hd x hx)).trans
    (mul_le_mul_of_nonneg_left hsq hC.le)) hy).trans_eq (by unfold f; ring)

theorem tube_flux_size {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n)
    (hh : ∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hf : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set E3} {g w : E3 → ℝ} {e x : E3},
      embedded_surface S → x ∈ S → x ∈ closedBall 0 (1 / 2) → defines_surface_at 2 g S x →
      ‖e‖ = 1 → (∀ y ∈ S, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ S, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      let h := graphHeight e w
      let n := gapLocalNormal g x
      ‖tubeFlux (F x) ‖gradient h x‖ (leafNormal h x) n‖ ≤ C * tubeTilt S e w x := by
  obtain ⟨L,hL,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := tube_flux_size_uniform hl hL
  exact ⟨C,hC,h hb hh hf hjet⟩

end RemovableSingularityLean.OneSidedCurvature
