/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadialError

/-!
# Uniform derivative estimate on geodesics

§5. After subtracting the two angular terms, the
derivative has a bound depending only on the integrand and the
ellipticity data. The normal and the shape columns use the local
defining equation, while the function being differentiated does not.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Vec" => Fin 2 → ℝ

open Filter Topology Metric FiniteGenus
local notation "U" => ball (0 : E3) 1

theorem flux_geodesic_estimate {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set E3} {γ V : ℝ → E3} {t : ℝ} {g : E3 → ℝ},
      embedded_surface S → massStationary F S → γ t ∈ closedBall (0 : E3) (1/2) →
      defines_surface_at 2 g S (γ t) → MassUnitAt S γ V t → (∀ᶠ r in 𝓝 t, γ r ∈ S) →
    let x := γ t
    let N := gapLocalNormal g
    let n := N x
    let e := fluxOrientedFrame n (V t)
    let P := frameHessian (F x) n e
    let A := higherAmbientShape N x e
    let H := fluxNormalChange F x n e
    let u : Vec := fun i => A i 0
    let v : Vec := fun i => A i 1
    let a := fun r => fluxRadialA F S (γ r) (V r)
    DifferentiableAt ℝ a t ∧ |deriv a t - (fluxL P H 0 u + fluxBeta P H v)| ≤ C := by
  obtain ⟨C,hC,herr⟩ := flux_radial_error_bound hl hf hell
  refine ⟨C,hC,?_⟩
  intro S γ V t g hs hstat hx hg hu hm x N n e P A H u v a
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  obtain ⟨he,ht⟩ := flux_oriented_frame hn hu.2.1 (flux_unit_normal hs hg hu hm).1
  have h := flux_geodesic_derivative hl hb hh hf hell hs hstat hx hg hu hm
  refine ⟨h.differentiableAt,?_⟩
  have ha : deriv a t = fluxL P H 0 u + fluxBeta P H v + fluxRadialError F ((x,n),e) := by
    refine h.deriv.trans ?_
    exact add_assoc _ _ _
  rw [ha,add_sub_cancel_left]
  exact herr _ (flux_frames_mem hx hn he ht)

end RemovableSingularityLean.IntrinsicFlux
