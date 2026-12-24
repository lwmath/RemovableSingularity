/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVPairField
public import RemovableSingularityLean.LocalGeometry.SVDiv
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-!
# Divergence identity for the classical Jacobi pairing

§2. Differentiate the weighted Jacobi flux. Fiber
homogeneity removes normal projections and all derivatives of
the flux involve at most second derivatives of the normal speed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

open ContinuousLinearMap

private theorem sv_pair_flux_deriv (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (hN : ContDiffAt ℝ 1 N x) (ht : ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x)) (hu : ContDiff ℝ 2 u)
    (w : Plane) (v : E3) :
    D (svPairFlux F X N u) x w v =
      D (joP F) (Z x) (D X x w,D N x w) v (svGrad X u x) +
        joP F (Z x) v (D (svGrad X u) x w) := by
  have hd := (hc.differentiableAt (by decide)).hasFDerivAt.prodMk
    (hN.differentiableAt one_ne_zero).hasFDerivAt
  have hp := (joP_diff hg).hasFDerivAt.comp (f := Z) x hd
  have hv := hasFDerivAt_const (𝕜 := ℝ) v x
  have h := (hp.clm_apply hv).clm_apply
    ((sv_grad_smooth hc hi ht hu).differentiableAt one_ne_zero).hasFDerivAt
  have hm := ((sv_pair_flux_smooth hc hi hN ht hg hu).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply hv
  have heq : (fun y => svPairFlux F X N u y v) =ᶠ[𝓝 x]
      fun y => joP F (Z y) v (svGrad X u y) := by
    have hz : ContinuousAt Z x := hc.continuousAt.prodMk hN.continuousAt
    filter_upwards [hz.eventually (hg.eventually (by simp))] with y hy
    exact joP_symmetric hy _ _
  have hf := hm.unique (h.congr_of_eventuallyEq heq)
  have he := DFunLike.congr_fun hf w
  simp only [add_apply, comp_apply, flip_apply, ContinuousLinearMap.prod_apply,
    zero_apply, map_zero, zero_add, Function.comp_apply] at he
  rw [add_comm]
  exact he

theorem sv_pair_point {A : E3 →L[ℝ] E3} {f : Fin 2 → E3}
    (hc : ContDiffAt ℝ 2 X x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ (z : E3) (t : ℝ), F (X x) (t • z) = |t| * F (X x) z)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪N x, f i⟫ = 0)
    (hu : ContDiff ℝ 2 u) :
    (∑ j, D (svWeight X u (svPairFlux F X N u) j) x (b j)) =
      ρ x * u x * joJacobi F (Z x) f (fun i => A (f i)) (u x) (svGrad X u x)
        (fun i => svHess X N u x (f i)) -
      -(ρ x * (joP F (Z x) (svGrad X u x) (svGrad X u x) -
        joQ F (Z x) f (fun i => A (f i)) * u x ^ 2)) := by
  let B := svPairFlux F X N u
  let dB := (D B x).comp (svLift X x)
  have hi' := hi.self_of_nhds
  have ht' := ht.self_of_nhds
  have hB := sv_pair_flux_smooth hc hi' hN ht' hg hu
  have hdB (i) : dB (D X x (b i)) = D B x (b i) := by
    rw [show dB = (D B x).comp (svLift X x) from rfl, comp_apply, sv_lift_basis hc hi' ht']
  have hv (i) : dB (f i) (f i) =
      D (joP F) (Z x) (f i,A (f i)) (f i) (svGrad X u x) +
        joP F (Z x) (f i) (svHess X N u x (f i)) := by
    obtain ⟨hl, hm⟩ := sv_lift_tangent hc hi' hn ht' hT (htf i)
    unfold dB B
    rw [comp_apply, sv_pair_flux_deriv hc hi' hN ht' hg hu, hl, hm]
    simp only [svHess, map_sub, map_smul, (joP_radial hg hh (f i)).2, smul_zero, sub_zero]
  have hr : svPairFlux F X N u x (N x) = 0 := (joP_radial hg hh _).2
  have hu' : ContDiffAt ℝ 1 u x := hu.contDiffAt.of_le (by decide)
  rw [sv_div_point hc hi hN hn ht hT hf htf hu' hB hdB, hr]
  simp only [hv, Finset.sum_add_distrib, joJacobi, joDiv, svPairFlux]
  ring

end RemovableSingularityLean.LocalGeometry
