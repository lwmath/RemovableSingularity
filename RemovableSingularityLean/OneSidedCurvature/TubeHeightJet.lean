/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightReference
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Height derivatives on vertical translates of the reference graph

§4. The Riesz isometry preserves the projected
Hessian bound. Vertical translation changes the height by a constant,
so both the gradient and its derivative agree on the entire line.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

theorem tube_height_jet {U : Set E3} {e : E3} {w : E3 → ℝ} {M : ℝ} (he : ‖e‖ = 1)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e))
    (hl : ∀ x ∈ U, ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1)
    (hm : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ w) (x - ⟪e,x⟫ • e)‖ ≤ M)
    {x : E3} (hx : x ∈ U) :
    let h := graphHeight e w
    ContDiffAt ℝ 2 h x ∧ ‖gradient h x‖ ∈ Icc (1 : ℝ) 2 ∧
      ‖fderiv ℝ (gradient h) x‖ ≤ M ∧ ∀ t : ℝ,
      gradient h (x + t • e) = gradient h x ∧
      fderiv ℝ (gradient h) (x + t • e) = fderiv ℝ (gradient h) x := by
  intro h
  obtain ⟨hc,h₁,h₂⟩ := graphHeight_jet_bounds he (hw x hx) (hl x hx) (hm x hx)
  refine ⟨hc,⟨?_,?_⟩,?_,?_⟩
  · have hb := abs_real_inner_le_norm (gradient h x) e
    rwa [inner_gradient_left,leaf_axial_derivative (graphHeight_translate he w)
      (hc.differentiableAt (by decide)),abs_one,he,mul_one] at hb
  · exact ((toDual ℝ E3).symm.norm_map (fderiv ℝ h x)).trans_le h₁
  · have hd := (hc.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hg := (toDual ℝ E3).symm.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt
    change HasFDerivAt (gradient h) _ x at hg
    have hM : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ h) x)).trans h₂
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
    rw [hg.fderiv]
    exact ((toDual ℝ E3).symm.norm_map (fderiv ℝ (fderiv ℝ h) x v)).trans_le
      ((fderiv ℝ (fderiv ℝ h) x).le_of_opNorm_le h₂ v)
  · intro t
    have ht (y : E3) : gradient h (y + t • e) = gradient h y := by
      rw [gradient,gradient,← fderiv_comp_add_right,
        show (fun z => h (z + t • e)) = fun z => h z + t from
          funext (fun z => graphHeight_translate he w z t),fderiv_add_const]
    refine ⟨ht x,?_⟩
    rw [← fderiv_comp_add_right,show (fun z => gradient h (z + t • e)) = gradient h from
      funext ht]

end RemovableSingularityLean.OneSidedCurvature
