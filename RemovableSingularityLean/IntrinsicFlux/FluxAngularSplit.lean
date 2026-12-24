/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngularForms
public import RemovableSingularityLean.IntrinsicFlux.FluxAngularMean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The normal contribution to the radial derivative

§5. Apply the matrix identity to the normal covector
and keep the exact trace remainder. Both the primitive and the
mean-zero assertion are tested on every tangent vector.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ

theorem flux_L_primitive {P : Mat} {l L : ℝ} (hl : 0 < l)
    (hp : P.IsSymm) (he : frameElliptic l L P) {H : Vec →ₗ[ℝ] Mat}
    (hs : ∀ w, (H w).IsSymm) (w : Vec) :
    let B := fluxAngularPrimitive P (H w) (H ((fluxJP P).mulVec w))
    Function.Periodic B (2*π) ∧ (∀ t, HasDerivAt B (fluxL P H t w) t) ∧
      (∫ t in (0 : ℝ)..2*π, fluxL P H t w) = 0 := by
  intro B
  refine ⟨flux_angular_periodic _ _ _,?_,?_⟩
  · intro t
    rw [flux_L_apply]
    exact flux_angular_primitive hl hp he (hs w) _ t
  · simp only [flux_L_apply]
    exact flux_angular_mean hl hp he (hs w) _

theorem flux_L_split {P A : Mat} {l L : ℝ}
    (hl : 0 < l) (hp : P.IsSymm) (ha : A.IsSymm) (he : frameElliptic l L P)
    (H : Vec →ₗ[ℝ] Mat) :
    let ρ := Real.sqrt P.det
    let u : Vec := fun i => A i 0
    let v : Vec := fun i => A i 1
    let z : Vec := fun i => fluxJP P i 1
    fluxDA P 0 (H u) = fluxL P H 0 u + fluxBeta P H v -
      ((P * A).trace / (ρ * P 1 1)) * fluxDRho P (H z) := by
  intro ρ u v z
  have hd := (sq_pos_of_pos hl).trans_le (higher_det_bounds hl hp he).1
  have hv : l ≤ P 1 1 := by simpa [frameQuadratic] using (he 0 1).1
  have hM : (fluxRotM P 0).mulVec u =
      ρ⁻¹ • (fluxJP P).mulVec v - ((P * A).trace / (ρ * P 1 1)) • z := by
    rw [(flux_frame_means hl hp he).1]
    funext i
    change (fluxMZero P * A) i 0 =
      ρ⁻¹ * (fluxJP P * A) i 1 - (P * A).trace / (ρ * P 1 1) * fluxJP P i 1
    rw [flux_frame_identity hp ha hd (hl.trans_le hv)]
    unfold ρ
    ring
  change fluxDA P 0 (H u) = fluxDA P 0 (H u) - fluxDRho P (H ((fluxRotM P 0).mulVec u))
    + ρ⁻¹ * fluxDRho P (H ((fluxJP P).mulVec v)) - _
  rw [hM,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

end RemovableSingularityLean.IntrinsicFlux
