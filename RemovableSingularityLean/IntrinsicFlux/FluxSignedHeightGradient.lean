/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcNormal
import RemovableSingularityLean.FiniteGenus.NormalCharts
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Gradient of a signed normal height

§5. Take a surface curve whose initial velocity is the
tangential gradient. Its image under the graph map is tangent to the
terminal sheet. Pairing with the terminal normal bounds the gradient
by the change of normal and the curvature term.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria FiniteGenus
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem flux_height_curve {S : Set E3} {p : E3} {ν : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hp : p ∈ S)
    (hν : ContinuousWithinAt ν S p ∧ ∀ᶠ z in 𝓝[S] p, euclideanUnitNormal S z (ν z))
    (hf : DifferentiableAt ℝ f p) :
    let w := gapBaseGradient S f p
    ⟪ν p,w⟫ = 0 ∧ fderiv ℝ f p w = ‖w‖ ^ 2 ∧
      ∃ γ : ℝ → E3, γ 0 = p ∧ HasDerivAt γ w 0 ∧ (∀ᶠ t in 𝓝 0, γ t ∈ S) := by
  intro w
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hp hν.1 hν.2
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hw : w = gradient f p - ⟪gapLocalNormal g p,gradient f p⟫ • gapLocalNormal g p :=
    higher_gradient_local hs hp hg hf
  have hv : ⟪gapLocalNormal g p,w⟫ = 0 := by
    rw [hw,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,
      mul_one,sub_self]
  refine ⟨by rw [he.self_of_nhdsWithin hp]; exact hv,?_,?_⟩
  · have h := real_inner_self_eq_norm_sq w
    conv_lhs at h => lhs; rw [hw]
    rwa [inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero,inner_gradient_left] at h
  obtain ⟨φ,_,he',hφ,hS,_,⟨i,hi,hi'⟩,_⟩ := normal_chart_of_equation hp hg hn ho
  obtain ⟨b,hb⟩ := (hi' w).mp hv
  let L : ℝ → Plane := fun t => t • b
  have h0 : L 0 = 0 := zero_smul ℝ b
  have hL : HasDerivAt L b 0 := by
    simpa only [one_smul,L] using (hasDerivAt_id' (0 : ℝ)).smul_const b
  refine ⟨φ ∘ L,(congrArg φ h0).trans he',?_,?_⟩
  · rw [← hb,← hi b]
    exact (hφ.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL h0.symm
  have hlim : Tendsto L (𝓝 0) (𝓝 0) := h0 ▸ hL.continuousAt.tendsto
  exact hlim.eventually hS

private theorem flux_height_estimate {n m w A : E3} {a C : ℝ}
    (hc : 0 ≤ C) (hm : ‖m‖ = 1) (hn : 1/2 ≤ ⟪m,n⟫)
    (hw : ⟪n,w⟫ = 0) (hA : ‖A‖ ≤ C * ‖w‖)
    (ho : ⟪m,w + (a • A + ‖w‖ ^ 2 • n)⟫ = 0) :
    ‖w‖ ≤ 2*(‖n-m‖ + |a| * C) := by
  rcases (norm_nonneg w).eq_or_lt with hz | hpos
  · rw [← hz]
    positivity
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right] at ho
  have h₁ := (le_abs_self _).trans (abs_real_inner_le_norm (n-m) w)
  rw [inner_sub_left,hw,zero_sub] at h₁
  have h₂ : -(a*⟪m,A⟫) ≤ |a| * (C * ‖w‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (by rw [hm,one_mul]; exact hA)) (abs_nonneg _)
  apply le_of_mul_le_mul_right _ hpos
  linarith only [h₁,h₂,ho,mul_le_mul_of_nonneg_left hn (sq_nonneg ‖w‖)]

theorem flux_signed_height_gradient {S : Set E3} {p q : E3} {ν : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hp : p ∈ S) (hq : q ∈ S) (he : p+f p • ν p = q)
    (hνp : ContinuousWithinAt ν S p ∧ ∀ᶠ z in 𝓝[S] p, euclideanUnitNormal S z (ν z))
    (hνq : ContinuousWithinAt ν S q ∧ ∀ᶠ z in 𝓝[S] q, euclideanUnitNormal S z (ν z))
    (hn : 1/2 ≤ ⟪ν q,ν p⟫) (hf : ContDiffAt ℝ 1 f p)
    (hgraph : ∀ᶠ z in 𝓝[S] p, z + f z • ν z ∈ S) :
    ‖gapBaseGradient S f p‖ ≤ 2*(‖ν p - ν q‖ + |f p| * gapBaseCurvature S p) := by
  let w := gapBaseGradient S f p
  have hd := hf.differentiableAt one_ne_zero
  obtain ⟨hw,hf',γ,h0,hγ,hm⟩ := flux_height_curve hs hp hνp hd
  have ht : Tendsto γ (𝓝 0) (𝓝[S] p) := by
    rw [← h0]
    exact tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousAt,hm⟩
  obtain ⟨hN,hA⟩ := flux_arc_normal (ν := ν) hs hγ hm (by rw [h0]; exact hνp)
  rw [h0] at hN hA
  have hD := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm
  rw [hf'] at hD
  let Y := fun t => γ t + f (γ t) • ν (γ t)
  have hY : HasDerivAt Y (w + (f p • svShape S ν p w + ‖w‖ ^ 2 • ν p)) 0 := by
    have h := hγ.add (hD.smul hN)
    simp only [Function.comp_apply,h0] at h
    exact h
  have hq' : Y 0 = q := by simp only [Y,h0,he]
  obtain ⟨hunit,g,hg,ho⟩ := hνq.2.self_of_nhdsWithin hq
  refine flux_height_estimate (show 0 ≤ gapBaseCurvature S p from Real.sqrt_nonneg _)
    hunit hn hw hA (ho _ ?_)
  have hg' : ContDiffAt ℝ 1 g q := hg.1.contDiffAt
  have hz : g ∘ Y =ᶠ[𝓝 0] fun _ => 0 := by
    have hlim : Tendsto Y (𝓝 0) (𝓝 q) := hq' ▸ hY.continuousAt.tendsto
    filter_upwards [ht.eventually hgraph,hlim.eventually hg.2.2] with t hts ht'
    exact ht'.mp hts
  exact ((hg'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hY hq'.symm).unique
    ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq hz)

end RemovableSingularityLean.IntrinsicFlux
