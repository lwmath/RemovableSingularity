/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLContinuous
public import RemovableSingularityLean.IntrinsicFlux.FluxGeodesicEstimate

/-!
# The radial estimate in ambient variables

§5. Apply both covectors directly to derivatives
of the local normal in the velocity and the positive transverse
direction. The transverse coefficient depends only on position
and the unit normal.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Vec" => Fin 2 → ℝ

open Filter Topology Metric FiniteGenus
local notation "U" => ball (0 : E3) 1

theorem flux_ambient_estimate {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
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
    let a := fun r => fluxRadialA F S (γ r) (V r)
    DifferentiableAt ℝ a t ∧
      |deriv a t - (fluxLFrame F ((x,n),e) (fderiv ℝ N x (e 0)) +
        fluxBetaSphere F (x,n) (fderiv ℝ N x (e 1)))| ≤ C := by
  obtain ⟨C,hC,hest⟩ := flux_geodesic_estimate hl hb hh hf hell
  obtain ⟨_,_,hframe⟩ := flux_frame_stationary hl hb hh hf hell
  refine ⟨C,hC,?_⟩
  intro S γ V t g hs hstat hx hg hu hm x N n e a
  let P := frameHessian (F x) n e
  let A := higherAmbientShape N x e
  let H := fluxNormalChange F x n e
  let u : Vec := fun i => A i 0
  let v : Vec := fun i => A i 1
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have ho := (flux_unit_normal hs hg hu hm).1
  obtain ⟨he,ht⟩ := flux_oriented_frame hn hu.2.1 ho
  have ha : A.IsSymm := (hframe hs hstat hu.1 hx hg he ht).2.2.1
  have hL : fluxLFrame F ((x,n),e) (fderiv ℝ N x (e 0)) = fluxL P H 0 u := by
    change fluxL P H 0 (fun i => ⟪e i,fderiv ℝ N x (e 0)⟫) = _
    exact congrArg (fluxL P H 0) (funext fun i =>
      (real_inner_comm _ _).trans (ha.apply i 0))
  have hβ : fluxBetaSphere F (x,n) (fderiv ℝ N x (e 1)) = fluxBeta P H v := by
    rw [flux_normal_column hg he ht ha 1]
    exact (flux_beta_in_frame hn hu.2.1 ho v).symm
  rw [hL,hβ]
  exact hest hs hstat hx hg hu hm

end RemovableSingularityLean.IntrinsicFlux
