/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import RemovableSingularityLean.OneSidedCurvature.TubeCrossIdentity
import RemovableSingularityLean.OneSidedCurvature.WeightTilt

/-!
# Area density of a graph over the horizontal coordinates

§4. The coordinate area vector pairs to one with the vertical
axis. Testing the adjugate formula against the height gradient shows
that the area vector is the height gradient itself.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem tube_graph_area {X : Plane → E3} {x : Plane} {a : Fin 2 → E3}
    {e : E3} {w : E3 → ℝ} (_hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (he : ‖e‖ = 1) (ha : tubeCross (a 0) (a 1) = e)
    (hbase : ∀ i j, ⟪a i,D X x (b j)⟫ = if i = j then 1 else 0)
    (hd : DifferentiableAt ℝ (graphHeight e w) (X x))
    (ht : ∀ j, ⟪leafNormal (graphHeight e w) (X x),D X x (b j)⟫ = 0) :
    joArea X x = ‖gradient (graphHeight e w) (X x)‖ := by
  let T := fun i => D X x (b i)
  let C := tubeCross (T 0) (T 1)
  let G := gradient (graphHeight e w) (X x)
  have hc₁ : ⟪C,e⟫ = 1 := by
    unfold C T
    rw [← ha,tube_cross_pair]
    simp only [hbase]
    simp
  have hg₁ : ⟪G,e⟫ = 1 :=
    inner_gradient_left.trans (leaf_axial_derivative (graphHeight_translate he w) hd)
  have hg (i) : ⟪G,T i⟫ = 0 := by
    obtain ⟨_,_,_,_,hs⟩ := graph_height_reference_normal he hd
    unfold G T
    rw [hs,real_inner_smul_left,ht,mul_zero]
  have hC : G = C := by
    apply ext_inner_right ℝ
    intro z
    have h := tube_cross_identity (a 0) (a 1) (T 0) (T 1) z
    dsimp only at h
    rw [ha,hc₁,one_smul] at h
    have hz := congrArg (inner ℝ G) h
    rw [inner_sub_right,real_inner_smul_right,hg₁,mul_one,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,hg,hg,mul_zero,mul_zero,add_zero] at hz
    exact sub_eq_zero.mp hz
  change joArea X x = ‖G‖
  rw [hC]
  apply (sq_eq_sq₀ (gapJac_pos hi).le (norm_nonneg _)).mp
  unfold C
  rw [tubeCross_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    sq (joArea X x),jo_area_square,sq]

end RemovableSingularityLean.OneSidedCurvature
