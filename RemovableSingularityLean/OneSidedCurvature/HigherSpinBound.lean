/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxBounds
public import RemovableSingularityLean.OneSidedCurvature.HigherWeakAngular
import Mathlib.Tactic.Positivity

/-!
# Signed flux estimates in graph coordinates

§4. Both lifted vectors are ambient tangent vectors, while
the divergence uses the planar weak exterior derivative multiplied by
the signed determinant and by minus one.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set Matrix Filter Topology RemovalCriteria
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Vec" => Fin 2 → ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "J" => (!![0, -1; 1, 0] : Mat)
local notation "D" => fderiv ℝ

@[expose] noncomputable def higherLift (Q : E3 →L[ℝ] Plane) (E : Fin 2 → Plane → E3)
    (x : Plane) (Z : Vec) : E3 :=
  higherAmbient (fun i => E i x) (higherComponents (fun i => Q (E i x)) Z)

@[expose] noncomputable def higherTurn (Q : E3 →L[ℝ] Plane) (E : Fin 2 → Plane → E3)
    (x : Plane) (Z : Vec) : E3 :=
  higherAmbient (fun i => E i x) (J *ᵥ higherComponents (fun i => Q (E i x)) Z)

theorem higher_spin_bound {l L C : ℝ} (hl : 0 < l) (hL : 0 < L) (hC : 0 < C) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ {P : Mat} {N : Plane → E3} {E : Fin 2 → Plane → E3} {x : Plane} {Q : E3 →L[ℝ] Plane}
        {a b V : ℝ} {da db : Vec},
        let v := fun i => Q (E i x)
        let w := fun m => higherConnection E x (v m) 0 1
        let X := da - (2*b) • higherSpin E x
        let Y := db + (2*a) • higherSpin E x
        let G := higherLift Q E x (higherLog a b V X Y)
        let W := higherTurn Q E x (higherAngular a b V X Y)
        let f := -(higherFrameDet v * higherAngularDensity a b V X Y (higherSpinDensity E x))
        P.IsSymm → frameElliptic l L P → 1 ≤ V → V ^ 2 = 1 + a ^ 2 + b ^ 2 →
        ‖N x‖ = 1 → DifferentiableAt ℝ N x → (∀ i, DifferentiableAt ℝ (E i) x) →
        (∀ᶠ z in 𝓝 x, Orthonormal ℝ (fun i => E i z)) → (∀ᶠ z in 𝓝 x, ∀ i, ⟪N z,E i z⟫ = 0) →
        (∀ i j, |higherChartShape Q N E x i j| ≤ L * V) →
        higherSq (higherDefect P (higherComponents v da - (2*b) • w)
          (higherComponents v db + (2*a) • w)) ≤ C * V ^ 4 →
        c * ‖G‖ ^ 2 - A * V ^ 2 ≤ ⟪W,G⟫ ∧ ‖W‖ ≤ A * (‖G‖ + V) ∧ -A * V ^ 2 ≤ f := by
  obtain ⟨c,A,hc,hA,h⟩ := higher_flux_bounds hl hL hC
  refine ⟨c,A,hc,hA,?_⟩
  intro P N E x Q a b V da db v w X Y G W f hs hp hv hv' hn hN hd he ht ha hr
  have hw : higherComponents v (higherSpin E x) = w := higher_connection_lift v E x
  have hxy := higher_covariant_lift v a b da db (higherSpin E x)
  have heq : higherFrameDet v * higherSpinDensity E x = -(higherChartShape Q N E x).det :=
    higher_gauss_lift hn hN hd he ht Q
  have hr' : higherSq (higherDefect P (higherComponents v X) (higherComponents v Y)) ≤
      C * V ^ 4 := by
    unfold X Y
    rwa [hxy.1,hxy.2,hw]
  have hG : G = higherAmbient (fun i => E i x)
      (higherLog a b V (higherComponents v X) (higherComponents v Y)) :=
    congrArg (higherAmbient _) (higher_log_lift v a b V X Y)
  have hW : W = higherAmbient (fun i => E i x)
      (J *ᵥ higherAngular a b V (higherComponents v X) (higherComponents v Y)) :=
    congrArg (fun t => higherAmbient (fun i => E i x) (J *ᵥ t)) (higher_angular_lift v a b V X Y)
  unfold f
  rw [hG,hW,higher_density_lift,heq]
  exact h hs hp he.self_of_nhds hv hv' ha hr'

end RemovableSingularityLean.OneSidedCurvature
