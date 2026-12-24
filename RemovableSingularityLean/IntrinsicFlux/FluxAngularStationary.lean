/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadialDerivative
public import RemovableSingularityLean.IntrinsicFlux.FluxFrameStationary
import Mathlib.Tactic.NormNum

/-!
# Angular forms of the stationary integrand

§5. The direction parameter has an explicit periodic
primitive for every test vector. The exact radial derivative uses
the two actual columns of the derivative of the normal and retains
the position and trace terms. Only third derivatives of the original
integrand enter.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ

open Metric FiniteGenus
local notation "U" => ball (0 : E3) 1

theorem flux_angular_stationary {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∀ {S : Set E3} {x : E3} {g : E3 → ℝ} {e : Fin 2 → E3},
      embedded_surface S → massStationary F S → x ∈ S → x ∈ closedBall (0 : E3) (1/2) →
      defines_surface_at 2 g S x → Orthonormal ℝ e → (∀ i, ⟪gapLocalNormal g x,e i⟫ = 0) →
    let N := gapLocalNormal g
    let n := N x
    let P := frameHessian (F x) n e
    let A := higherAmbientShape N x e
    let H := fluxNormalChange F x n e
    let ρ := Real.sqrt P.det
    let u : Vec := fun i => A i 0
    let v : Vec := fun i => A i 1
    let z : Vec := fun i => fluxJP P i 1
    (∀ w : Vec,
      let B := fluxAngularPrimitive P (H w) (H ((fluxJP P).mulVec w))
      Function.Periodic B (2*π) ∧ (∀ t, HasDerivAt B (fluxL P H t w) t) ∧
        (∫ t in (0 : ℝ)..2*π, fluxL P H t w) = 0) ∧
    ∀ {X : ℝ → E3} {E : ℝ → Fin 2 → E3}, X 0 = x → E 0 = e → HasDerivAt X (e 0) 0 →
      (∀ i, ∃ c : ℝ, HasDerivAt (fun t => E t i) (c • n) 0) →
      let Q := fun t => frameHessian (F (X t)) (N (X t)) (E t)
      HasDerivAt (fun t => (Q t).det / Q t 1 1)
        (fluxL P H 0 u + fluxBeta P H v + fluxDA P 0 (fluxFrameChange F x n e (e 0) 0) +
          mixedNormalTrace F x n / (ρ * P 1 1) * fluxDRho P (H z)) 0 := by
  intro S x g e hs hstat hx hx' hg he ht N n P A H ρ u v z
  obtain ⟨L,_,hframe⟩ := flux_frame_stationary hl hb hh hf hell
  obtain ⟨hp,hell',ha,htr,_⟩ := hframe hs hstat hx hx' hg he ht
  have hxU : x ∈ U := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hx'
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have hF := hf x hxU n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hH (w) : (H w).IsSymm :=
    flux_frame_change_symm hF e 0 (w 0 • e 0 + w 1 • e 1)
  exact ⟨flux_L_primitive hl hp hell' hH,
    flux_radial_derivative hl hg he ht hF (hh x hxU) hp hell' ha htr⟩

end RemovableSingularityLean.IntrinsicFlux
