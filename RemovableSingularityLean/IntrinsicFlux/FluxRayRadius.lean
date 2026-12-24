/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxScaledBranchError
public import RemovableSingularityLean.IntrinsicFlux.FluxRayBranch
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniform logarithmic radius error along the selected rays

§5. Before applying the core cutoff,
the formula extends to every positive time strictly before the stop.
The normal, frame, divergence and local smooth branch all come from
the given surface and its selection.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1

private theorem flux_ray_window {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hK : K ⊆ ball (0:E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T) {x : E3} (hx : x ∈ S ∩ V) :
    x ∈ closedBall (0:E3) (1/2) ∧ 0 < fluxRadius S P d k x := by
  have hscale := hsel.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hpos,_,_,_,hsub,_⟩ := (hscale (1/4) ⟨by norm_num,le_rfl⟩).2 x hx
  have hxK : x ∈ S ∩ K := hsub (subset_closure ⟨hx.1,(intrinsicEDist_self hx.1).trans_lt
    (ENNReal.ofReal_pos.mpr hpos)⟩)
  have hx' : x ∈ closedBall (0:E3) (1/2) := mem_closedBall.mpr
    ((mem_ball.mp (hK hxK.2)).le.trans (by norm_num))
  exact ⟨hx',pos_of_mul_pos_right hpos (by norm_num)⟩

theorem flux_ray_radius {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let G := fun y : E3 => F (c + τ • y)
    ∀ {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ},
      embedded_surface S → 0 < d → 0 < k → K ⊆ ball (0:E3) (1/4) →
      FluxTurnSelection S V K H d k P A T →
      ∀ {p : E3}, p ∈ fluxContributing S P V d k →
      ∀ {θ t : ℝ}, θ ∈ Ioc (-π) π → t ∈ Ioo 0 (T p θ) →
      let s := fluxRadius S P d k
      let x := (A p (t,θ)).1
      let e := fluxDirection S s x
      let Z := fun y => Real.log (fluxOuterRadius G S s y)
      DifferentiableWithinAt ℝ Z S x ∧
        ‖fluxIntrinsicTensor G S x (gapBaseGradient S Z x) -
          (fluxRadialA G S x e / s x) • e‖ ≤
          C * (1 + gapBaseCurvature S x + |fluxError S s x|) := by
  obtain ⟨C,hC,h⟩ := flux_scaled_branch_error hl hb hh hf hell
  refine ⟨C,hC,?_⟩
  intro c τ hτ G S V K P H d k A T hs hd hk hK hsel p hp θ t hθ ht s x e Z
  obtain ⟨hx,_,_,u,hu,_,ha,hr⟩ := flux_ray_branch hs hd hk hsel hp hθ ht
  have hfan := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨a,b,δ,hδ,_,_,_,hA,_⟩,_,_,_,hstop⟩ := hfan p hp
  have ht' : t ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2.trans (hstop θ hθ).1.2⟩
  let γ := fun r => (A p (r,θ)).1
  let Y := fun r => (A p (r,θ)).2
  have hunit : MassUnitAt S γ Y t := (hA t ht' θ).1
  have hm : ∀ᶠ r in 𝓝 t, γ r ∈ S :=
    (isOpen_Ioo.eventually_mem ht').mono fun r hr => (hA r hr θ).1.1
  obtain ⟨hx',hsx⟩ := flux_ray_window hK hsel hx
  exact @h c τ hτ S s u γ Y t hs hx' hunit hm hsx hu ha hr
end RemovableSingularityLean.IntrinsicFlux
