/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightTilt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# Shape operator of the reference graph

§4. Differentiate the vertically translated upward unit
normal after projecting the input onto the tangent plane of the graph.
The resulting operator agrees with the differential on tangent vectors
and annihilates the graph normal.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

/-- The graph shape operator extended by zero on the normal line. -/
@[expose] noncomputable def tubeReference (e : E3) (w : E3 → ℝ) (x : E3) : E3 →L[ℝ] E3 :=
  let n := fun y => NormedSpace.normalize (gradient (graphHeight e w) y)
  (fderiv ℝ n x).comp (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (n x)).smulRight (n x))

variable {U : Set E3} {e : E3} {w : E3 → ℝ}

/-- The differential is unchanged in graph tangent directions. -/
theorem tubeReference_tangent {x v : E3}
    (hv : ⟪leafNormal (graphHeight e w) x,v⟫ = 0) :
    tubeReference e w x v = fderiv ℝ (leafNormal (graphHeight e w)) x v := by
  let n := leafNormal (graphHeight e w)
  change fderiv ℝ n x (v - ⟪n x,v⟫ • n x) = fderiv ℝ n x v
  rw [show ⟪n x,v⟫ = 0 from hv, zero_smul, sub_zero]

/-- The ambient extension sends the upward normal to zero. -/
theorem tubeReference_normal {x : E3} (he : ‖e‖ = 1)
    (hd : DifferentiableAt ℝ (graphHeight e w) x) :
    tubeReference e w x (leafNormal (graphHeight e w) x) = 0 := by
  let n := leafNormal (graphHeight e w)
  have hn : ‖n x‖ = 1 := (graph_height_reference_normal he hd).2.2.2.1
  change fderiv ℝ n x (n x - ⟪n x,n x⟫ • n x) = 0
  rw [real_inner_self_eq_norm_sq, hn, one_pow, one_smul, sub_self, map_zero]

/-- Both the upward normal and its shape operator are constant on each
vertical line, including the line through a point of the graph. -/
theorem tubeReference_translate (he : ‖e‖ = 1) (w : E3 → ℝ) (x : E3) (t : ℝ) :
    tubeReference e w (x + t • e) = tubeReference e w x := by
  let n := leafNormal (graphHeight e w)
  have hn (y : E3) : n (y + t • e) = n y := by
    have hg : gradient (graphHeight e w) (y + t • e) = gradient (graphHeight e w) y := by
      rw [gradient, gradient, ← fderiv_comp_add_right,
        show (fun z => graphHeight e w (z + t • e)) = fun z => graphHeight e w z + t from
          funext (fun z => graphHeight_translate he w z t), fderiv_add_const]
    unfold n leafNormal
    rw [hg]
  have hd : fderiv ℝ n (x + t • e) = fderiv ℝ n x := by
    rw [← fderiv_comp_add_right, show (fun z => n (z + t • e)) = n from funext hn]
  change (fderiv ℝ n (x + t • e)).comp
      (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (n (x + t • e))).smulRight (n (x + t • e))) =
    (fderiv ℝ n x).comp (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (n x)).smulRight (n x))
  rw [hd, hn]

/-- The reference operator is continuous wherever the graph has the stated
pointwise C² regularity and slope bound. -/
theorem weight_reference (he : ‖e‖ = 1)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e))
    (hl : ∀ x ∈ U, ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1) :
    ContinuousOn (tubeReference e w) U := by
  intro x hx
  let h := graphHeight e w
  let n := fun y => NormedSpace.normalize (gradient h y)
  have hc : ContDiffAt ℝ 2 h x := (graphHeight_jet_bounds he (hw x hx) (hl x hx) le_rfl).1
  have hg : ContDiffAt ℝ 1 (gradient h) x :=
    (toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hc.fderiv_right (m := 1) (by norm_num))
  have hne : gradient h x ≠ 0 := by
    have ha : ⟪gradient h x,e⟫ = 1 := by
      rw [inner_gradient_left, leaf_axial_derivative (graphHeight_translate he w)
        (hc.differentiableAt (by norm_num))]
    intro hz
    rw [hz, inner_zero_left] at ha
    exact zero_ne_one ha
  have hn : ContDiffAt ℝ 1 n x :=
    ((hg.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hg
  let T : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  have hp : ContDiffAt ℝ 1 (fun y =>
      ContinuousLinearMap.id ℝ E3 - (T (n y)).smulRight (n y)) x :=
    contDiffAt_const.sub ((T.contDiff.contDiffAt.comp x hn).smulRight hn)
  exact ((hn.continuousAt_fderiv one_ne_zero).clm_comp hp.continuousAt).continuousWithinAt

end RemovableSingularityLean.OneSidedCurvature
