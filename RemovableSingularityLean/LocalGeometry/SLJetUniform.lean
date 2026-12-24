/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBJetTrace
import RemovableSingularityLean.LocalGeometry.SLJetScaling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Size and Lipschitz bounds on the full graph jet domain

§2. Join the two positions and two area vectors by straight
segments. The area vectors have a common axial component one, so
the entire segment stays at distance at least one from the zero section.
No bound on the derivative of the slope is needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric RemovalCriteria
open scoped RealInnerProductSpace

local notation "B" => ball (0 : E3) 1

private theorem slope_hessian_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {D : Set E} {C : ℝ} {z w : E}
    (hD : Convex ℝ D) (hw : w ∈ D) (hz : z ∈ D)
    (hc : ∀ u ∈ D, ContDiffAt ℝ 3 f u)
    (hb : ∀ u ∈ D, ‖iteratedFDeriv ℝ 3 f u‖ ≤ C) :
    ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) w‖ ≤ C * dist z w := by
  rw [dist_eq_norm]
  refine hD.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fderiv ℝ (fderiv ℝ f)) ?_ ?_ hw hz
  · intro u hu
    exact (((hc u hu).fderiv_right (m := 2) le_rfl).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero
  · intro u hu
    have h := hb u hu
    rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one] at h
    exact h

/-- Uniform estimates for the vertical Hessian and mixed trace on
the product of the full position ball and the affine slice of normals. -/
theorem slope_uniform_coefficients {F : E3 → E3 → ℝ} {n : E3} {L : ℝ} (R : ℝ) (hn : ‖n‖ = 1)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hu : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) :
    let W := B ×ˢ (closedBall (0 : E3) R ∩ {v : E3 | ⟪n, v⟫ = 1})
    let C := 3 * (R * L)
    let P := fun z : E3 × E3 => fderiv ℝ (fderiv ℝ (F z.1)) z.2
    let H := fun z : E3 × E3 => mixedNormalTrace F z.1 z.2
    (∀ z ∈ W, ‖P z‖ ≤ C ∧ |H z| ≤ C) ∧
      ∀ z ∈ W, ∀ w ∈ W, ‖P z - P w‖ ≤ C * dist z w ∧ |H z - H w| ≤ C * dist z w := by
  intro W C P H
  let J := fderiv ℝ (fderiv ℝ (Function.uncurry F))
  have hconv : Convex ℝ W := by
    refine (convex_ball _ _).prod ((convex_closedBall _ _).inter ?_)
    exact convex_hyperplane (innerSL ℝ n).isLinear 1
  have hband (z) (hz : z ∈ W) : 1 ≤ ‖z.2‖ := by
    have h : ⟪n, z.2⟫ = 1 := hz.2.2
    simpa only [h, hn, one_mul] using real_inner_le_norm n z.2
  have hhom (x) (hx : x ∈ B) (v : E3) (t : ℝ) (ht : 0 < t) :
      Function.uncurry F (x, t • v) = t * Function.uncurry F (x, v) := by
    simpa only [Function.uncurry_apply_pair, abs_of_pos ht] using hh x hx v t
  have hc (z) (hz : z ∈ W) : ContDiffAt ℝ 3 (Function.uncurry F) z :=
    hf z.1 hz.1 z.2 (norm_pos_iff.mp (one_pos.trans_le (hband z hz)))
  have hb (z) (hz : z ∈ W) : ‖J z‖ ≤ R * L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) z‖ ≤ R * L :=
    slope_joint_derivatives isOpen_ball hz.1 hhom hf (hu z.1 hz.1) (hband z hz)
      (mem_closedBall_zero_iff.mp hz.2.1)
  have hp (z) (hz : z ∈ W) (v w : E3) : P z v w = J z (0, v) (0, w) :=
    chart_vertical_hessian (x := z.1) (n := z.2) ((hc z hz).of_le (by decide)) v w
  have ht (z) (hz : z ∈ W) : H z =
      ∑ i, J z (EuclideanSpace.basisFun (Fin 3) ℝ i, 0) (0, EuclideanSpace.basisFun (Fin 3) ℝ i) :=
    graphbound_trace_identity (x := z.1) (n := z.2) ((hc z hz).of_le (by decide))
  constructor
  · intro z hz
    obtain ⟨hP, hH⟩ := graphbound_joint_components (hp z hz) (ht z hz)
    unfold C
    exact ⟨by linarith only [hP, (hb z hz).1, norm_nonneg (J z)],
      by linarith only [hH, (hb z hz).1]⟩
  · intro z hz w hw
    have hdiff (v u : E3) : (P z - P w) v u = (J z - J w) (0, v) (0, u) := by
      simp only [sub_apply, hp z hz, hp w hw]
    obtain ⟨hP, hH⟩ := graphbound_joint_components (c := H z - H w) hdiff (by
      rw [ht z hz, ht w hw, ← Finset.sum_sub_distrib]
      simp only [sub_apply])
    have hJ : ‖J z - J w‖ ≤ R * L * dist z w :=
      slope_hessian_lipschitz hconv hw hz hc (fun u hu => (hb u hu).2)
    unfold C
    exact ⟨by linarith only [hP, hJ, norm_nonneg (J z - J w)],
      by linarith only [hH, hJ]⟩

end RemovableSingularityLean.LocalGeometry
