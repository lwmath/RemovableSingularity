/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngularSplit
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChange
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalColumn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Radial derivative of the angular coefficient

§5. Along a curve with the specified initial tangent
and parallel frame, split off the derivative in position and the
exact stationary trace contribution. The two remaining terms are
the angular covector on the first column and β on the second.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ

open Filter Topology FiniteGenus

theorem flux_radial_derivative {F : E3 → E3 → ℝ} {S : Set E3} {g : E3 → ℝ}
    {x : E3} {e : Fin 2 → E3} {l L : ℝ} (hl : 0 < l)
    (hg : defines_surface_at 2 g S x) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪gapLocalNormal g x,e i⟫ = 0)
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (x,gapLocalNormal g x))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) :
    let N := gapLocalNormal g
    let n := N x
    let P := frameHessian (F x) n e
    let A := higherAmbientShape N x e
    let H := fluxNormalChange F x n e
    let ρ := Real.sqrt P.det
    let u : Vec := fun i => A i 0
    let v : Vec := fun i => A i 1
    let z : Vec := fun i => fluxJP P i 1
    P.IsSymm → frameElliptic l L P → A.IsSymm → (P * A).trace = -mixedNormalTrace F x n →
    ∀ {X : ℝ → E3} {E : ℝ → Fin 2 → E3}, X 0 = x → E 0 = e → HasDerivAt X (e 0) 0 →
      (∀ i, ∃ c : ℝ, HasDerivAt (fun t => E t i) (c • n) 0) →
      let Q := fun t => frameHessian (F (X t)) (N (X t)) (E t)
      HasDerivAt (fun t => (Q t).det / Q t 1 1)
        (fluxL P H 0 u + fluxBeta P H v + fluxDA P 0 (fluxFrameChange F x n e (e 0) 0) +
          mixedNormalTrace F x n / (ρ * P 1 1) * fluxDRho P (H z)) 0 := by
  intro N n P A H ρ u v z hp hell ha htr X E hx he' hX hE Q
  have hn : DifferentiableAt ℝ N (X 0) := by
    rw [hx]
    exact (gap_local_normal_eventually hg).self_of_nhds.1.differentiableAt one_ne_zero
  have hN := hn.hasFDerivAt.comp_hasDerivAt 0 hX
  rw [hx] at hN
  have hc : fderiv ℝ N x (e 0) = u 0 • e 0 + u 1 • e 1 := flux_normal_column hg he ht ha 0
  rw [hc] at hN
  have hQ := flux_parallel_frame hf hh hx (show (N ∘ X) 0 = n from congrArg N hx) he' hX hN hE
  have h0 : Q 0 = P := by unfold Q; rw [hx,he']
  have hd := (sq_pos_of_pos hl).trans_le (higher_det_bounds hl hp hell).1
  have hv := hl.trans_le (flux_phase_derivatives hl hp hell 0).2.1
  have hA := (flux_coeff_change hd h0 hQ hv).2.2.1
  have hD (M : Mat) : fluxRotD M 0 = M 1 1 := by simp [fluxRotD,frameQuadratic]
  simp only [hD] at hA
  change HasDerivAt (fun t => (Q t).det / Q t 1 1)
    (fluxDA P 0 (fluxFrameChange F x n e (e 0) (u 0 • e 0 + u 1 • e 1))) 0 at hA
  have hsplit : fluxDA P 0 (H u) = fluxL P H 0 u + fluxBeta P H v -
      ((P * A).trace / (ρ * P 1 1)) * fluxDRho P (H z) :=
    flux_L_split hl hp ha hell H
  rw [htr] at hsplit
  rw [flux_normal_change,map_add] at hA
  convert hA using 1
  change _ = _ + fluxDA P 0 (H u)
  rw [hsplit]
  ring

end RemovableSingularityLean.IntrinsicFlux
