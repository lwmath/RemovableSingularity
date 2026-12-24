/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherWedgeLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The angular density in planar and orthonormal coordinates

§4. First compute the density using the weak partials
in the projected disk, then multiply by the signed change of frame.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Vec" => Fin 2 → ℝ

@[expose] noncomputable def higherAngularDensity (a b V : ℝ) (X Y : Vec) (k : ℝ) : ℝ :=
  2 * higherWedge X Y / V^4 + 2 * (a^2+b^2) * k / V^2

theorem higher_angular_lift (v : Fin 2 → Plane) (a b V : ℝ) (X Y : Vec) :
    higherComponents v (higherAngular a b V X Y) =
      higherAngular a b V (higherComponents v X) (higherComponents v Y) := by
  ext i
  simp only [higherAngular, higherComponents, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Fin.sum_univ_two]
  ring

theorem higher_log_lift (v : Fin 2 → Plane) (a b V : ℝ) (X Y : Vec) :
    higherComponents v (higherLog a b V X Y) =
      higherLog a b V (higherComponents v X) (higherComponents v Y) := by
  ext i
  simp only [higherLog, higherComponents, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Fin.sum_univ_two]
  ring

theorem higher_density_lift (v : Fin 2 → Plane) (a b V : ℝ) (X Y : Vec) (k : ℝ) :
    higherFrameDet v * higherAngularDensity a b V X Y k =
      higherAngularDensity a b V (higherComponents v X) (higherComponents v Y)
        (higherFrameDet v * k) := by
  rw [higherAngularDensity, higherAngularDensity, higher_wedge_lift]
  ring

theorem higher_covariant_lift (v : Fin 2 → Plane) (a b : ℝ) (da db w : Vec) :
    higherComponents v (da - (2*b) • w) = higherComponents v da - (2*b) • higherComponents v w ∧
    higherComponents v (db + (2*a) • w) = higherComponents v db + (2*a) • higherComponents v w := by
  constructor <;> ext i <;>
    simp only [higherComponents, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
      Fin.sum_univ_two] <;> ring

/-- Identify the weak derivative of the multiplier times the numerator,
with the coefficient written using real powers as in the weak chain rule. -/
theorem higher_density_product {a b V : ℝ} (hv : V ^ 2 = 1 + a ^ 2 + b ^ 2)
    (hp : 0 < V) (da db w : Vec) (k : ℝ) :
    let N := a • db - b • da + (2*(a^2+b^2)) • w
    let Z := a • da + b • db
    let dN := 2 * higherWedge da db + 4 * higherWedge Z w + 2 * (a^2+b^2) * k
    let dW := fun i => (-2 : ℝ) * V ^ ((-2 : ℝ) - 2) * Z i
    higherWedge dW N + V ^ (-2 : ℝ) * dN =
      higherAngularDensity a b V (da - (2*b) • w) (db + (2*a) • w) k := by
  intro N Z dN dW
  have h₂ : V ^ (-2 : ℝ) = (V^2)⁻¹ := by rw [Real.rpow_neg hp.le]; simp
  have h₄ : V ^ ((-2 : ℝ) - 2) = (V^4)⁻¹ := by
    rw [show (-2 : ℝ) - 2 = -(4 : ℝ) by norm_num]
    rw [Real.rpow_neg hp.le]
    simp
  refine Eq.trans ?_ (higher_angular_deriv hv da db w k)
  change higherWedge dW N + V ^ (-2 : ℝ) * dN =
    -2 * higherWedge Z N / V^4 + dN / V^2
  simp only [higherWedge, dW, h₂, h₄]
  ring

end RemovableSingularityLean.OneSidedCurvature
