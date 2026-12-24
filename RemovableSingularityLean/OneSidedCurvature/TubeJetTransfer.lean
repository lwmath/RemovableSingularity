/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeJet
import RemovableSingularityLean.OneSidedCurvature.TubeTaylor
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing divergence densities on vertical lines

§4. The first variation density at a point only sees
the value and derivative of the ambient height gradient. Compare
two evaluations of the same model on a product segment.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry FiniteGenus RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff Manifold

local notation "B" => ball (0 : E3) 1
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ


theorem tube_jet_eq {F : E3 → E3 → ℝ} {h : E3 → ℝ} {x : E3}
    (hc : ContDiffAt ℝ 2 h x)
    (hp : DifferentiableAt ℝ (Function.uncurry (tubeGenerator F)) (x,gradient h x))
    (n : E3) :
    tubeJet F (gradient h x) (fderiv ℝ (gradient h) x) (x,n) =
      firstVariationDensity F (tubeDirection F h) x n := by
  let L := fderiv ℝ (gradient h) x
  let g := fun y => gradient h x + L (y - x)
  let Y := fun y => tubeGenerator F y (g y)
  have he : g x = gradient h x := by simp [g]
  have hg : HasFDerivAt g L x := by
    have H := (L.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x)).const_add
      (gradient h x)
    rw [ContinuousLinearMap.comp_id] at H
    exact H
  have ha := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk hg
  have hb := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    ((jo_grad_contdiff hc).differentiableAt one_ne_zero).hasFDerivAt
  have hd : fderiv ℝ Y x = fderiv ℝ (tubeDirection F h) x := by
    have h' : HasFDerivAt (Function.uncurry (tubeGenerator F))
        (fderiv ℝ (Function.uncurry (tubeGenerator F)) (x,gradient h x)) (x,g x) := by
      rw [he]
      exact hp.hasFDerivAt
    have hy := h'.comp x ha
    exact hy.fderiv.trans (hp.hasFDerivAt.comp x hb).fderiv.symm
  change firstVariationDensity F Y x n = _
  rw [firstVariationDensity_eq_contraction,firstVariationDensity_eq_contraction,hd]
  rw [show Y x = tubeDirection F h x from (congrArg (tubeGenerator F x) he)]

theorem tube_jet_compare {F : E3 → E3 → ℝ} {v x y n N : E3} {L : E3 →L[ℝ] E3}
    {C : ℝ} (hx : x ∈ closedBall 0 (1 / 2)) (hy : y ∈ closedBall 0 (1 / 2))
    (hn : ‖n‖ = 1) (hN : ‖N‖ = 1) (ha : 0 ≤ ⟪n,N⟫)
    (hb : ∀ p : E3 × E3, p.1 ∈ closedBall 0 (1 / 2) → ‖p.2‖ ∈ Icc (1 / 2 : ℝ) 1 →
      DifferentiableAt ℝ (tubeJet F v L) p ∧ ‖fderiv ℝ (tubeJet F v L) p‖ ≤ C) :
    |tubeJet F v L (x,n) - tubeJet F v L (y,N)| ≤ C * max ‖x - y‖ ‖n - N‖ := by
  have H (p) (hp : p ∈ segment ℝ (y,N) (x,n)) :
      DifferentiableAt ℝ (tubeJet F v L) p ∧ ‖fderiv ℝ (tubeJet F v L) p‖ ≤ C := by
    obtain ⟨a,b,ha',hb',hab,rfl⟩ := hp
    apply hb
    · exact (convex_closedBall (0 : E3) (1 / 2)) hy hx ha' hb' hab
    · exact tube_chord hN hn (by rwa [real_inner_comm]) ⟨a,b,ha',hb',hab,rfl⟩
  have hs : Convex ℝ (segment ℝ (y,N) (x,n)) := convex_segment _ _
  have h := hs.norm_image_sub_le_of_norm_fderiv_le (fun p hp => (H p hp).1)
    (fun p hp => (H p hp).2) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [Real.norm_eq_abs,Prod.norm_def] at h
  exact h

end RemovableSingularityLean.OneSidedCurvature
