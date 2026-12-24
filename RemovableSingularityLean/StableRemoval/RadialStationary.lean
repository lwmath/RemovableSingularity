/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialParallel
public import RemovableSingularityLean.StableRemoval.RadialCoefficient
public import RemovableSingularityLean.IntrinsicFlux.FluxLContinuous
import RemovableSingularityLean.IntrinsicFlux.FluxAngularStationary
import RemovableSingularityLean.IntrinsicFlux.FluxNormalColumn
import RemovableSingularityLean.IntrinsicFlux.FluxFrameStationary
import Mathlib.Tactic.Ring

/-!
# Stationary decomposition of the polar derivative

§7. Use the stationary frame identity at the current
position. Its two covectors can then be transported to the puncture
by compactness of the frame set.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "D" => fderiv ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

theorem radial_stationary_derivative {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → L ≤ F y n)
    (hh : ∀ y ∈ U, ∀ z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w : E3, ⟪n,w⟫ = 0 →
      L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {g : E3 → ℝ} {x : E3}
    (hs : embedded_surface S) (hstat : massStationary F S) (hx : x ∈ S)
    (hr : x ∈ closedBall (0:E3) (1/2)) (hg : defines_surface_at 2 g S x)
    (hp : svProj (gapLocalNormal g x) x ≠ 0)
    (hφ : DifferentiableAt ℝ (radialFrameA F) (radialChartData (gapLocalNormal g) x)) :
    let n := gapLocalNormal g
    let E := radialChart n
    let p := radialChartData n x
    let w := E 0 x
    let m := ⟪D (E 0) x w,E 1 x⟫
    D (radialFrameA F ∘ radialChartData n) x w - m * D (radialFrameA F) p (fluxSpin p) =
      fluxLFrame F p (D n x w) + fluxBetaSphere F (x,n x) (D n x (E 1 x)) +
        fluxRadialError F p := by
  intro n E p w m
  let e := fun i => E i x
  let P := frameHessian (F x) (n x) e
  let A := higherAmbientShape n x e
  let H := fluxNormalChange F x (n x) e
  let u := fun i => A i 0
  let v := fun i => A i 1
  have hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1 := (gap_local_normal_eventually hg).mono fun _ h => h.2.1
  have hd : DifferentiableAt ℝ n x :=
    (gap_local_normal_eventually hg).self_of_nhds.1.differentiableAt one_ne_zero
  obtain ⟨he,ht⟩ := (radial_connection hn hd hp).2.1.self_of_nhds
  obtain ⟨_,_,hframe⟩ := flux_frame_stationary hL hb hh hf hell
  have ha : A.IsSymm := (hframe hs hstat hx hr hg he ht).2.2.1
  have hL' : fluxLFrame F p (D n x w) = fluxL P H 0 u := by
    change fluxL P H 0 (fun i => ⟪e i,D n x (e 0)⟫) = _
    exact congrArg (fluxL P H 0) (funext fun i =>
      (real_inner_comm _ _).trans (ha.apply i 0))
  have hβ : fluxBetaSphere F (x,n x) (D n x (E 1 x)) = fluxBeta P H v := by
    change fluxBetaSphere F (x,n x) (D n x (e 1)) = _
    rw [flux_normal_column hg he ht ha 1]
    exact (flux_beta_in_frame hn.self_of_nhds (he.1 0) (ht 0) v).symm
  obtain ⟨X,Y,hX,hY,hX',hY',hder⟩ := radial_parallel_path hn hd hp
  have h := (flux_angular_stationary hL hb hh hf hell hs hstat hx hr hg he ht).2
    (X := X) (E := Y) hX hY hX' hY'
  have h' := (hder _ hφ).unique h
  rw [hL',hβ]
  unfold fluxRadialError
  rw [← add_assoc]
  exact h'

end RemovableSingularityLean.StableRemoval
