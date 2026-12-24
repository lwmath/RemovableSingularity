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
# Normal difference controlled by the signed height gradient

§5. Project the terminal normal onto the initial
tangent plane. Differentiate the graph along this vector. Since
the normal derivative is tangent, the height times the shape
operator contributes at most one quarter of the squared projection.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria FiniteGenus
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem flux_height_projection {n m : E3} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hc : 1/2 ≤ ⟪m,n⟫) :
    let w := m - ⟪m,n⟫ • n
    ⟪n,w⟫ = 0 ∧ ⟪m,w⟫ = ‖w‖ ^ 2 ∧ ‖n-m‖ ≤ 2 * ‖w‖ := by
  intro w
  have ht : ⟪n,w⟫ = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,
      real_inner_comm m n,sub_self]
  have hw : ⟪m,w⟫ = ‖w‖ ^ 2 := by
    have h := real_inner_self_eq_norm_sq w
    conv_lhs at h => lhs; unfold w
    rwa [inner_sub_left,real_inner_smul_left,ht,mul_zero,sub_zero] at h
  refine ⟨ht,hw,?_⟩
  have hsq : ‖w‖ ^ 2 = 1 - ⟪m,n⟫ ^ 2 := by
    rw [← hw]
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hm,one_pow,sq]
  have hle : ⟪m,n⟫ ≤ 1 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm m n).trans (by rw [hm,hn,mul_one]))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le (norm_nonneg _))).mp
  rw [norm_sub_sq_real,hn,hm,real_inner_comm m n,mul_pow,hsq]
  linarith only [mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ 1 + 2 * ⟪m,n⟫ by linarith only [hc])]

private theorem flux_reverse_estimate {n m w A G : E3} {a C : ℝ}
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hw : ⟪m,w⟫ = ‖w‖ ^ 2) (ha : |a| * C ≤ 1/4)
    (hA : ‖A‖ ≤ C * ‖w‖) (ht : ⟪m,A⟫ = ⟪w,A⟫)
    (ho : ⟪m,w + (a • A + ⟪G,w⟫ • n)⟫ = 0) : ‖w‖ ≤ 2 * ‖G‖ := by
  rcases (norm_nonneg w).eq_or_lt with hz | hpos
  · rw [← hz]
    exact mul_nonneg two_pos.le (norm_nonneg _)
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,hw,ht] at ho
  have h₁ : -(a*⟪w,A⟫) ≤ 1/4 * ‖w‖ ^ 2 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hA (norm_nonneg _))) (abs_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖w‖)]
  have h₂ : -(⟪G,w⟫ * ⟪m,n⟫) ≤ ‖G‖ * ‖w‖ := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (by rw [hm,hn,one_mul,mul_one])
  apply le_of_mul_le_mul_right _ hpos
  linarith only [h₁,h₂,ho,sq_nonneg ‖w‖]

private theorem flux_reverse_curve {S : Set E3} {p w : E3} {ν : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hp : p ∈ S)
    (hν : ContinuousWithinAt ν S p ∧ ∀ᶠ z in 𝓝[S] p, euclideanUnitNormal S z (ν z))
    (hf : DifferentiableAt ℝ f p) (hw : ⟪ν p,w⟫ = 0) :
    fderiv ℝ f p w = ⟪gapBaseGradient S f p,w⟫ ∧
    ∃ γ : ℝ → E3, γ 0 = p ∧ HasDerivAt γ w 0 ∧ (∀ᶠ t in 𝓝 0, γ t ∈ S) := by
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hp hν.1 hν.2
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  rw [he.self_of_nhdsWithin hp] at hw
  constructor
  · rw [higher_gradient_local hs hp hg hf,inner_sub_left,real_inner_smul_left,hw,
      mul_zero,sub_zero,inner_gradient_left]
  obtain ⟨φ,_,he',hφ,hS,_,⟨i,hi,hi'⟩,_⟩ := normal_chart_of_equation hp hg hn ho
  obtain ⟨b,hb⟩ := (hi' w).mp hw
  let L : ℝ → Plane := fun t => t • b
  have h0 : L 0 = 0 := zero_smul ℝ b
  have hL : HasDerivAt L b 0 := by
    simpa only [one_smul,L] using (hasDerivAt_id' (0 : ℝ)).smul_const b
  refine ⟨φ ∘ L,(congrArg φ h0).trans he',?_,?_⟩
  · rw [← hb,← hi b]
    exact (hφ.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL h0.symm
  have hlim : Tendsto L (𝓝 0) (𝓝 0) := h0 ▸ hL.continuousAt.tendsto
  exact hlim.eventually hS

theorem flux_signed_height_reverse {S : Set E3} {p q : E3} {ν : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hp : p ∈ S) (hq : q ∈ S) (he : p+f p • ν p = q)
    (hνp : ContinuousWithinAt ν S p ∧ ∀ᶠ z in 𝓝[S] p, euclideanUnitNormal S z (ν z))
    (hνq : ContinuousWithinAt ν S q ∧ ∀ᶠ z in 𝓝[S] q, euclideanUnitNormal S z (ν z))
    (hn : 1/2 ≤ ⟪ν q,ν p⟫) (hf : ContDiffAt ℝ 1 f p)
    (hgraph : ∀ᶠ z in 𝓝[S] p, z + f z • ν z ∈ S)
    (hsmall : |f p| * gapBaseCurvature S p ≤ 1/4) :
    ‖ν p - ν q‖ ≤ 4 * ‖gapBaseGradient S f p‖ := by
  let w := ν q - ⟪ν q,ν p⟫ • ν p
  have hnp := (hνp.2.self_of_nhdsWithin hp).1
  obtain ⟨hnq,g,hg,ho⟩ := hνq.2.self_of_nhdsWithin hq
  obtain ⟨hw,hmw,hdist⟩ := flux_height_projection hnp hnq hn
  have hd := hf.differentiableAt one_ne_zero
  obtain ⟨hf',γ,h0,hγ,hm⟩ := flux_reverse_curve hs hp hνp hd hw
  have ht : Tendsto γ (𝓝 0) (𝓝[S] p) := by
    rw [← h0]
    exact tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousAt,hm⟩
  obtain ⟨hN,hA⟩ := flux_arc_normal (ν := ν) hs hγ hm (by rw [h0]; exact hνp)
  rw [h0] at hN hA
  have htA : ⟪ν p,svShape S ν p w⟫ = 0 := by
    have hunit : (fun t => ⟪(ν ∘ γ) t,(ν ∘ γ) t⟫) =ᶠ[𝓝 0] fun _ => 1 := by
      filter_upwards [ht.eventually hνp.2] with t h
      rw [real_inner_self_eq_norm_sq,Function.comp_apply,h.1,one_pow]
    have h := (hN.inner ℝ hN).unique ((hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq hunit)
    change ⟪ν (γ 0),svShape S ν p w⟫ + ⟪svShape S ν p w,ν (γ 0)⟫ = 0 at h
    rw [h0,real_inner_comm (ν p)] at h
    linarith only [h]
  have hpair : ⟪ν q,svShape S ν p w⟫ = ⟪w,svShape S ν p w⟫ := by
    conv_rhs => lhs; unfold w
    rw [inner_sub_left,real_inner_smul_left,htA,mul_zero,sub_zero]
  have hD := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm
  rw [hf'] at hD
  let Y := fun t => γ t + f (γ t) • ν (γ t)
  have hY : HasDerivAt Y (w + (f p • svShape S ν p w + ⟪gapBaseGradient S f p,w⟫ • ν p)) 0 := by
    have h := hγ.add (hD.smul hN)
    simp only [Function.comp_apply,h0] at h
    exact h
  have hq' : Y 0 = q := by simp only [Y,h0,he]
  have hg' : ContDiffAt ℝ 1 g q := hg.1.contDiffAt
  have hz : g ∘ Y =ᶠ[𝓝 0] fun _ => 0 := by
    have hlim : Tendsto Y (𝓝 0) (𝓝 q) := hq' ▸ hY.continuousAt.tendsto
    filter_upwards [ht.eventually hgraph,hlim.eventually hg.2.2] with t hts ht'
    exact ht'.mp hts
  have htan := ((hg'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hY
    hq'.symm).unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq hz)
  have hbound := flux_reverse_estimate hnp hnq hmw hsmall hA hpair (ho _ htan)
  linarith only [hdist,hbound]

end RemovableSingularityLean.IntrinsicFlux
