/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation

/-!
# Signed minors in the projected planar chart

§4. The pairing of the oriented area vectors gives the signed
Jacobian. Expanding one vector triple product in two ways gives the
adjugate formula in the original tangent directions.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open WithLp Matrix
open scoped RealInnerProductSpace

private theorem tube_dot (a b : E3) : ⟪a,b⟫ = ofLp a ⬝ᵥ ofLp b := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

theorem tube_cross_pair (u v X Y : E3) :
    ⟪tubeCross X Y,tubeCross u v⟫ = ⟪u,X⟫ * ⟪v,Y⟫ - ⟪u,Y⟫ * ⟪v,X⟫ := by
  rw [real_inner_comm]
  simp only [tube_dot]
  exact cross_dot_cross (ofLp u) (ofLp v) (ofLp X) (ofLp Y)

private theorem tube_cross_left (a b c : E3) :
    tubeCross (tubeCross a b) c = ⟪a,c⟫ • b - ⟪b,c⟫ • a := by
  simp only [tube_dot,tubeCross,ofLp_toLp,cross_cross_eq_smul_sub_smul]
  rfl

theorem tube_cross_identity (u v X Y z : E3) :
    let e := tubeCross u v
    let N := tubeCross X Y
    ⟪N,e⟫ • z - ⟪N,z⟫ • e =
      (⟪u,z⟫ * ⟪v,Y⟫ - ⟪u,Y⟫ * ⟪v,z⟫) • X +
      (⟪u,X⟫ * ⟪v,z⟫ - ⟪u,z⟫ * ⟪v,X⟫) • Y := by
  intro e N
  rw [real_inner_comm e N,real_inner_comm z N,← tube_cross_left]
  unfold N e
  rw [tubeCross_cross,tube_cross_left]
  simp only [inner_sub_left,real_inner_smul_left]
  rw [sub_eq_add_neg,← neg_smul,neg_sub,mul_comm ⟪v,z⟫ ⟪u,Y⟫,mul_comm ⟪v,z⟫ ⟪u,X⟫]

end RemovableSingularityLean.OneSidedCurvature
