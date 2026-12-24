/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadialA
public import RemovableSingularityLean.IntrinsicFlux.FluxUnitNormal
public import RemovableSingularityLean.IntrinsicFlux.FluxAngularStationary
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.NormNum

/-!
# The angular derivative along unit geodesics

§5. The velocity and its positive quarter turn supply
the parallel frame. The coefficient on the left is independent of the
local equation used on the right.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ

open Filter Topology Metric FiniteGenus
local notation "U" => ball (0 : E3) 1

theorem flux_geodesic_derivative {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∀ {S : Set E3} {γ V : ℝ → E3} {t : ℝ} {g : E3 → ℝ},
      embedded_surface S → massStationary F S → γ t ∈ closedBall (0 : E3) (1/2) →
      defines_surface_at 2 g S (γ t) → MassUnitAt S γ V t → (∀ᶠ r in 𝓝 t, γ r ∈ S) →
    let x := γ t
    let N := gapLocalNormal g
    let n := N x
    let e := fluxOrientedFrame n (V t)
    let P := frameHessian (F x) n e
    let A := higherAmbientShape N x e
    let H := fluxNormalChange F x n e
    let ρ := Real.sqrt P.det
    let u : Vec := fun i => A i 0
    let v : Vec := fun i => A i 1
    let z : Vec := fun i => fluxJP P i 1
    HasDerivAt (fun r => fluxRadialA F S (γ r) (V r))
      (fluxL P H 0 u + fluxBeta P H v + fluxDA P 0 (fluxFrameChange F x n e (e 0) 0) +
        mixedNormalTrace F x n / (ρ * P 1 1) * fluxDRho P (H z)) t := by
  intro S γ V t g hs hstat hx hg hu hm x N n e P A H ρ u v z
  have hd := hu.2.2.1
  have hnear := hd.continuousAt.eventually (gap_local_normal_eventually hg)
  obtain ⟨hc,hn,_⟩ := hnear.self_of_nhds
  obtain ⟨ho,c,hc'⟩ := flux_unit_normal hs hg hu hm
  obtain ⟨he,ht⟩ := flux_oriented_frame hn hu.2.1 ho
  have hN := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hd
  have hpar := flux_oriented_parallel (N := N ∘ γ) (hnear.mono fun _ h => h.2.1) ho hN hc'
  let X := fun r => γ (r + t)
  let E := fun r => fluxOrientedFrame (N (X r)) (V (r + t))
  have hX : HasDerivAt X (V t) 0 :=
    HasDerivAt.comp_add_const (f := γ) 0 t (by rwa [zero_add])
  have hE (i) : ∃ d : ℝ, HasDerivAt (fun r => E r i) (d • n) 0 := by
    obtain ⟨d,h⟩ := hpar i
    exact ⟨d, HasDerivAt.comp_add_const (f := fun r => fluxOrientedFrame (N (γ r)) (V r) i)
      0 t (by rw [zero_add]; exact h)⟩
  have ha := (flux_angular_stationary hl hb hh hf hell hs hstat hu.1 hx hg he ht).2
    (X := X) (E := E) (by simp [X]) (by simp [E,X,N]) hX hE
  dsimp only at ha
  conv at ha =>
    rhs
    rw [← sub_self t]
  have ha' := ha.comp_sub_const t t
  have hxU : γ t ∈ U := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hx
  refine ha'.congr_of_eventuallyEq ?_
  filter_upwards [hm,hnear,hd.continuousAt.eventually (isOpen_ball.eventually_mem hxU)]
    with r hr hrg hrU
  simp only [X,E,sub_add_cancel]
  exact flux_radial_a_eq hs hr hrg.2.2.1 (hh _ hrU) _

end RemovableSingularityLean.IntrinsicFlux
