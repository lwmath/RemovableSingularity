/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayBranch
import RemovableSingularityLean.IntrinsicFlux.FluxGradient
import RemovableSingularityLean.IntrinsicFlux.FluxTurnCurvature
import Mathlib.Tactic.NormNum

/-!
# Geometric data for differentiation on the core annulus

§5. The selected direction is the gradient
of the shifted length before the stop. This includes the punctured
core and the core circle.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_radius_ray_data (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hK : K ⊆ ball (0:E3) (1/4)) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {θ t : ℝ} (hθ : θ ∈ Ioc (-π) π) (ht : t ∈ Ioo 0 (T p θ)) :
    let x := (A p (t,θ)).1
    let s := fluxRadius S P d k
    let e := fluxDirection S s x
    x ∈ S ∩ V ∧ x ∈ closedBall (0:E3) (1/2) ∧
      s x = k * cappedRadius S d p / 20 + t ∧ 0 < s x ∧
      s x * (1 + gapBaseCurvature S x) ≤ 8 ∧ DifferentiableWithinAt ℝ s S x ∧
      gapBaseGradient S s x = e ∧ ‖e‖ = 1 ∧ e ∈ tangentConeAt ℝ S x := by
  intro x s e
  obtain ⟨hx,_,hxt,u,hu,hgrad,ha,_⟩ := flux_ray_branch hs hd hk hsel hp hθ ht
  have hscale := hsel.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hpos,_,_,_,hsub,_⟩ := (hscale (1/4) ⟨by norm_num,le_rfl⟩).2 x hx
  have hxK : x ∈ S ∩ K := hsub (subset_closure ⟨hx.1,(intrinsicEDist_self hx.1).trans_lt
    (ENNReal.ofReal_pos.mpr hpos)⟩)
  have hx' : x ∈ closedBall (0:E3) (1/2) := mem_closedBall.mpr
    ((mem_ball.mp (hK hxK.2)).le.trans (by norm_num))
  obtain ⟨hsx,hsize⟩ := (flux_turn_curvature hs hsel).2.1 x hx
  have he : s =ᶠ[𝓝[S] x] u := ha.mono fun _ h => h.1
  have hh : e = gapBaseGradient S u x := (ha.self_of_nhdsWithin hx.1).2.1
  refine ⟨hx,hx',hxt,hsx,hsize,
    (hu.differentiableAt (by decide)).differentiableWithinAt.congr_of_eventuallyEq_of_mem he hx.1,
    ?_,?_,?_⟩
  · rw [hh]
    simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,he.fderivWithin_eq_of_mem hx.1]
  · rw [hh]
    exact (ha.self_of_nhdsWithin hx.1).2.2.2
  have hfan := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨a,b,δ,hδ,_,_,_,hA,_⟩,_,_,_,hstop⟩ := hfan p hp
  have ht' : t ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2.trans (hstop θ hθ).1.2⟩
  rw [hh,hgrad]
  exact flux_tangent hs ⟨fun r => (A p (r,θ)).1,t,rfl,(hA t ht' θ).1.2.2.1,
    (isOpen_Ioo.eventually_mem ht').mono fun r hr => (hA r hr θ).1.1⟩
end RemovableSingularityLean.IntrinsicFlux
