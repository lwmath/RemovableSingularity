/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherSpinBound
import Mathlib.Tactic.Ring

/-!
# Signed pullback of the logarithmic test

§4. The rotation defining the angular flux contributes
the same minus sign as the signed divergence density. Division by
the projected frame determinant then cancels the area factor.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Matrix
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Vec" => Fin 2 → ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "J" => (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)

variable {E : Fin 2 → Plane → E3} {Q : E3 →L[ℝ] Plane} {y : Plane}

private theorem higher_turn_pair (θ Z : Vec) {G : E3}
    (h : ∀ i, higherComponents (fun j => Q (E j y)) Z i = ⟪G, E i y⟫) :
    ⟪higherTurn Q E y θ,G⟫ =
      -(higherFrameDet (fun i => Q (E i y)) * higherWedge Z θ) := by
  rw [← higher_wedge_lift, real_inner_comm]
  simp [higherTurn, higherAmbient, Fin.sum_univ_two, inner_add_right, real_inner_smul_right,
    higherWedge, h, Matrix.mulVec, dotProduct]
  ring

theorem higher_turn_test {Δ : ℝ} (hΔ : 0 < Δ)
    (hd : Δ = higherFrameDet (fun i => Q (E i y))) (he : Orthonormal ℝ (fun i => E i y))
    (θ Z : Vec) (V η ψ g : ℝ) (L : Plane →L[ℝ] ℝ) (G : E3)
    (hg : ∀ i, L (Q (E i y)) = ⟪G, E i y⟫) :
    (V ^ η * (ψ * -(Δ * g) +
      ⟪higherTurn Q E y θ, (η * ψ) • higherLift Q E y Z + G⟫)) / Δ =
      -(V ^ η * (ψ * g + η * ψ * higherWedge Z θ +
        higherWedge (fun i => L (e i)) θ)) := by
  have h₁ : ∀ i, higherComponents (fun j => Q (E j y)) Z i =
      ⟪higherLift Q E y Z, E i y⟫ := by
    intro i
    simp only [higherLift, higherAmbient, sum_inner, real_inner_smul_left,
      orthonormal_iff_ite.mp he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h₂ : ∀ i, higherComponents (fun j => Q (E j y)) (fun k => L (e k)) i =
      ⟪G, E i y⟫ := fun i => (higher_components_apply _ L i).trans (hg i)
  rw [inner_add_right, real_inner_smul_right, higher_turn_pair θ Z h₁,
    higher_turn_pair θ _ h₂, ← hd, div_eq_iff hΔ.ne']
  ring

end RemovableSingularityLean.OneSidedCurvature
