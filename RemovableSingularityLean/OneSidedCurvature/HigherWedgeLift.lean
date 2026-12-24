/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFrameDet
public import RemovableSingularityLean.OneSidedCurvature.HigherWeakDefect
public import RemovableSingularityLean.OneSidedCurvature.HigherForm
import Mathlib.Tactic.Ring

/-!
# Alternating derivatives in the orthonormal frame

§4. Keep the signed determinant when converting the
planar density and both first derivatives to the moving frame.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Vec" => Fin 2 → ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem higher_components_apply (v : Fin 2 → Plane) (L : Plane →L[ℝ] ℝ) (i : Fin 2) :
    higherComponents v (fun k => L (e k)) i = L (v i) := by
  simp only [higherComponents, ← smul_eq_mul, ← map_smul, ← map_sum, (e).sum_repr]

theorem higher_wedge_lift (v : Fin 2 → Plane) (X Y : Vec) :
    higherWedge (higherComponents v X) (higherComponents v Y) =
      higherFrameDet v * higherWedge X Y := by
  simp [higherWedge, higherComponents, higherFrameDet, Fin.sum_univ_two]
  ring

private theorem higher_pair_basis (v w : Plane) (F G : Plane →L[ℝ] E3) :
    ⟪F v,G w⟫ = ∑ i, ∑ j, v i * w j * ⟪F (e i),G (e j)⟫ := by
  conv_lhs => rw [← (e).sum_repr v, ← (e).sum_repr w, map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]

theorem higher_pair_lift (v : Fin 2 → Plane) (F G : Plane →L[ℝ] E3) :
    ⟪F (v 1), G (v 0)⟫ - ⟪F (v 0), G (v 1)⟫ =
      higherFrameDet v * (⟪F (e 1), G (e 0)⟫ - ⟪F (e 0), G (e 1)⟫) := by
  rw [higher_pair_basis, higher_pair_basis (v 0)]
  simp only [higherFrameDet, Fin.sum_univ_two]
  ring

/-- Components of the connection are linear in their direction. -/
theorem higher_connection_lift (v : Fin 2 → Plane) (E : Fin 2 → Plane → E3) (y : Plane) :
    higherComponents v (fun i => higherConnection E y (e i) 0 1) =
      fun i => higherConnection E y (v i) 0 1 := by
  funext i
  simp only [higherConnection, Matrix.of_apply, higherComponents,
    ← real_inner_smul_left, ← sum_inner, ← map_smul, ← map_sum, (e).sum_repr]

/-- In the convention ∇E₀ = ω E₁ the signed density of dω in the
moving frame is minus the determinant of the shape form. -/
theorem higher_gauss_lift {y : Plane} {N : Plane → E3} {E : Fin 2 → Plane → E3}
    (hn : ‖N y‖ = 1) (hN : DifferentiableAt ℝ N y)
    (hd : ∀ i, DifferentiableAt ℝ (E i) y)
    (he : ∀ᶠ z in 𝓝 y, Orthonormal ℝ (fun i => E i z))
    (ht : ∀ᶠ z in 𝓝 y, ∀ i, ⟪N z,E i z⟫ = 0) (Q : E3 →L[ℝ] Plane) :
    higherFrameDet (fun i => Q (E i y)) *
      (⟪D (E 0) y (e 1), D (E 1) y (e 0)⟫ - ⟪D (E 0) y (e 0), D (E 1) y (e 1)⟫) =
      -(higherChartShape Q N E y).det := by
  rw [← higher_pair_lift]
  exact higher_connection_curvature hn hN hd he ht Q

end RemovableSingularityLean.OneSidedCurvature
