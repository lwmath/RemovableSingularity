/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallPair
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-!
# Divergence bounds for the vertical gap

§4. Subtract the actual flux equations. Keep the
height error in the flux so that no derivative of a variable
coefficient is needed. The constants are independent of the disk
and of the distance between the two graphs.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem wall_div_sub {X Y : Plane → Plane →L[ℝ] ℝ} {y : Plane}
    (hx : ContDiffAt ℝ 1 X y) (hy : ContDiffAt ℝ 1 Y y) :
    wallDiv (X - Y) y = wallDiv X y - wallDiv Y y := by
  unfold wallDiv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hx' := ((hx.differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (basis j)))
  have hy' := ((hy.differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (basis j)))
  exact DFunLike.congr_fun (hx'.hasFDerivAt.sub hy'.hasFDerivAt).fderiv (basis j)

theorem tube_wall_gap {F : E3 → E3 → ℝ} {l L : ℝ} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    (hl : 0 < l) (hL : 0 < L)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hu : ∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L)
    (hell : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n u u)
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n,i v⟫ = 0)
    {y : Plane} {u v : Plane → ℝ} (hc : ContDiffAt ℝ 2 u y) (hc' : ContDiffAt ℝ 2 v y)
    (hs : i y + u y • n ∈ Ω) (ht : i y + v y • n ∈ Ω)
    (hd : ‖fderiv ℝ u y‖ ≤ 2) (hd' : ‖fderiv ℝ v y‖ ≤ 2) :
    let G := fun j : Jet => F (i j.1 + j.2.1 • n) (n - i j.2.2)
    let g := u - v
    let X := wallFlux G u - wallFlux G v
    wallDiv (wallFlux G u) y = fderiv ℝ G (y,u y,gradient u y) (0,1,0) →
    wallDiv (wallFlux G v) y = fderiv ℝ G (y,v y,gradient v y) (0,1,0) →
    let p := gradient g y
    ContDiffAt ℝ 1 g y ∧ ContDiffAt ℝ 1 X y ∧
    ‖X y‖ ≤ 3 * L * (|g y| + ‖p‖) ∧
    l / 3 ^ 3 * ‖p‖ ^ 2 ≤ X y p + 3 * L * |g y| * ‖p‖ ∧
    |wallDiv X y| ≤ 3 * L * (|g y| + ‖p‖) := by
  intro G g X he he' p
  have hp : p = gradient u y - gradient v y := by
    apply (toDual ℝ Plane).injective
    unfold p g
    rw [map_sub,toDual_gradient,toDual_gradient,toDual_gradient]
    exact ((hc.differentiableAt (by decide)).hasFDerivAt.sub
      (hc'.differentiableAt (by decide)).hasFDerivAt).fderiv
  have hub : ‖gradient u y‖ ≤ 2 := by rwa [← (toDual ℝ Plane).norm_map,toDual_gradient]
  have hvb : ‖gradient v y‖ ≤ 2 := by rwa [← (toDual ℝ Plane).norm_map,toDual_gradient]
  obtain ⟨hg,hg',hz,hp',hmono⟩ := tube_wall_pair hl hL hh hf hu hell hn hi hs ht hub hvb
  have hu' := wallFlux_smooth hc hg
  have hv' := wallFlux_smooth hc' hg'
  refine ⟨(hc.sub hc').of_le (by decide),hu'.sub hv',?_,?_,?_⟩
  · rw [hp]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [Real.norm_eq_abs]
    exact hp' w
  · rw [hp]
    exact hmono
  · unfold X
    rw [wall_div_sub hu' hv',he,he',hp]
    exact hz


end RemovableSingularityLean.OneSidedCurvature
