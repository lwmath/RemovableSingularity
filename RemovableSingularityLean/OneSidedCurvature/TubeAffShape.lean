/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Identifying the shape in a reference graph chart

§4. The derivative of the chart normal agrees with the
ambient derivative on the two coordinate vectors. The reciprocal frame
and the common zero normal column determine the extended operator.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem tube_aff_shape {X N : Plane → E3} {x : Plane} {A : E3 →L[ℝ] E3}
    {e : E3} {w : E3 → ℝ}
    (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x)) (hn : ‖N x‖ = 1)
    (ht : ∀ i, ⟪N x,D X x (b i)⟫ = 0)
    (hN : N =ᶠ[𝓝 x] leafNormal (graphHeight e w) ∘ X)
    (hA : ∀ i, A (D X x (b i)) = D N x (b i)) (hzero : A (N x) = 0)
    (hh : ContDiffAt ℝ 2 (graphHeight e w) (X x)) (he : ‖e‖ = 1) :
    A = tubeReference e w (X x) := by
  let h := graphHeight e w
  have hd : DifferentiableAt ℝ h (X x) := hh.differentiableAt (by decide)
  have heq : N x = leafNormal h (X x) := hN.self_of_nhds
  have hp : gradient h (X x) ≠ 0 := by
    have hu : ⟪gradient h (X x),e⟫ = 1 :=
      inner_gradient_left.trans (leaf_axial_derivative (graphHeight_translate he w) hd)
    intro hz
    rw [hz,inner_zero_left] at hu
    exact zero_ne_one hu
  have hL : DifferentiableAt ℝ (leafNormal h) (X x) := (tube_shape_formula hh hp).1
  have hT (i) : A (D X x (b i)) = tubeReference e w (X x) (D X x (b i)) := by
    have ht' : ⟪leafNormal (graphHeight e w) (X x),D X x (b i)⟫ = 0 := heq ▸ ht i
    rw [hA,hN.fderiv_eq,fderiv_comp x hL (hc.differentiableAt (by decide)),
      ContinuousLinearMap.comp_apply,tubeReference_tangent ht']
  have hz : tubeReference e w (X x) (N x) = 0 := by
    rw [heq]
    exact tubeReference_normal he hd
  obtain ⟨_,hy,hdual⟩ := jo_dual hc hi ht
  apply ContinuousLinearMap.ext
  intro v
  have hex := jo_dual_expand hn ht hy hdual v
  rw [← sub_add_cancel v (⟪N x,v⟫ • N x),← hex]
  simp only [map_add,map_sum,map_smul,hT,hzero,hz]

theorem tube_reference_norm {U : Set E3} {e : E3} {w : E3 → ℝ} {M : ℝ} (he : ‖e‖ = 1)
    (hw : ∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e))
    (hl : ∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1)
    (hm : ∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ M)
    {y : E3} (hy : y ∈ U) : ‖tubeReference e w y‖ ≤ M := by
  obtain ⟨hc,hg,hD,_⟩ := tube_height_jet he hw hl hm hy
  exact (tube_shape_norm hc hg.1).2.2.trans hD

end RemovableSingularityLean.OneSidedCurvature
