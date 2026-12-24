/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVCompact
public import RemovableSingularityLean.LocalGeometry.AVRegular
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating a variation supported over a compact set

§2. On the compact unit bundle above the support, continuous
time derivatives have a common bound for a single time interval. Pass
to the quotient for measurability and dominate by a multiple of the
indicator of the finite-mass part of the varifold.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped InnerProductSpace RealInnerProductSpace

open Bundle NormedSpace
open scoped Bundle ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

open Set Metric Filter Topology MeasureTheory
variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
    {K : Set N} {a : ℝ → AVPlane N → ℝ}

private theorem av_uniform_regular (hk : IsCompact K)
    (hr : ∀ p : AVUnit N, ∀ᶠ u in 𝓝 ((0 : ℝ),p), avRegular (fun t q => a t (avForget q)) u)
    (hz : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ P, P.base ∉ K → a t P = 0) :
    ∃ I : Set ℝ, IsCompact I ∧ I ∈ 𝓝 (0 : ℝ) ∧
      (∀ t ∈ I, ∀ p : AVUnit N, avRegular (fun t q => a t (avForget q)) (t,p)) ∧
      ∀ t ∈ I, ∀ P, P.base ∉ K → (fun s => a s P) =ᶠ[𝓝 t] (fun _ => 0) := by
  let C := {p : AVUnit N | p.val.1 ∈ K}
  let R := {u : ℝ × AVUnit N | avRegular (fun t q => a t (avForget q)) u}
  have hs : {(0 : ℝ)} ×ˢ C ⊆ interior R := by
    rintro ⟨_,p⟩ ⟨rfl,_⟩
    exact mem_interior_iff_mem_nhds.mpr (hr p)
  obtain ⟨U,W,hu,_,hu₀,hw,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton (av_compact hk) isOpen_interior hs
  obtain ⟨r,h₀,hi⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hu.mem_nhds (hu₀ (mem_singleton _))) hz.eventually_nhds)
  refine ⟨_,isCompact_closedBall _ _,closedBall_mem_nhds _ h₀,?_,?_⟩
  · intro t ht p
    by_cases hp : p ∈ C
    · exact interior_subset (hprod (show (t,p) ∈ U ×ˢ W from ⟨(hi ht).1,hw hp⟩))
    have hc : IsClosed C := hk.isClosed.preimage
      ((FiberBundle.continuous_proj E3 (fun x : N => TangentSpace I₃ x)).comp
        continuous_subtype_val)
    have hzero : avRegular (fun _ _ : _ => (0 : ℝ)) (t,p) := by
      refine ⟨continuousAt_const,?_,differentiableAt_const _⟩
      simp only [deriv_const]
      exact continuousAt_const
    apply hzero.congr
    filter_upwards [prod_mem_nhds (hi ht).2 (hc.isOpen_compl.mem_nhds hp)] with u h
    exact h.1 (avForget u.2) h.2
  · intro t ht P hP
    exact ((hi ht).2).mono fun _ hs => hs P hP

/-- For every sufficiently small time the increment itself is integrable. -/
theorem av_eventually_integrable {μ : Measure (AVPlane N)} (hk : IsCompact K)
    (hm : μ {P : AVPlane N | P.base ∈ K} < ⊤)
    (hr : ∀ p : AVUnit N, ∀ᶠ u in 𝓝 ((0 : ℝ),p), avRegular (fun t q => a t (avForget q)) u)
    (hz : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ P, P.base ∉ K → a t P = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Integrable (a t) μ := by
  obtain ⟨I,_,h₀,hreg,hoff⟩ := av_uniform_regular hk hr hz
  let S := {P : AVPlane N | P.base ∈ K}
  have hs : MeasurableSet S := (hk.isClosed.preimage av_base_continuous).measurableSet
  filter_upwards [h₀] with t ht
  have hc : Continuous (a t) := by
    apply continuous_coinduced_dom.mpr
    rw [continuous_iff_continuousAt]
    exact fun p => (hreg t ht p).1.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  obtain ⟨A,hA⟩ := (av_compact hk).exists_bound_of_continuousOn
    ((hc.comp av_forget_continuous).continuousOn)
  have hb : Integrable (S.indicator fun _ => A) μ :=
    (integrableOn_const hm.ne).integrable_indicator hs
  apply hb.mono' hc.aestronglyMeasurable
  filter_upwards with P
  by_cases hp : P ∈ S
  · have h := hA (avRep P) hp
    rw [Function.comp_apply, av_forget_rep] at h
    rw [indicator_of_mem hp]
    exact h
  · rw [indicator_of_notMem hp, (hoff t ht P hp).eq_of_nhds, norm_zero]

/-- Differentiation of a compactly supported energy increment on the
unoriented bundle, allowing arbitrary mass away from the support. -/
theorem av_integral {μ : Measure (AVPlane N)} (hk : IsCompact K)
    (hm : μ {P : AVPlane N | P.base ∈ K} < ⊤)
    (hr : ∀ p : AVUnit N, ∀ᶠ u in 𝓝 ((0 : ℝ),p), avRegular (fun t q => a t (avForget q)) u)
    (hz : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ P, P.base ∉ K → a t P = 0) :
    Integrable (fun P => deriv (fun s => a s P) 0) μ ∧
    HasDerivAt (fun t => ∫ P, a t P ∂μ) (∫ P, deriv (fun s => a s P) 0 ∂μ) 0 := by
  obtain ⟨I,hI,h₀,hreg,hoff⟩ := av_uniform_regular hk hr hz
  let S := {P : AVPlane N | P.base ∈ K}
  let D (t : ℝ) (P : AVPlane N) := deriv (fun s => a s P) t
  have hs : MeasurableSet S := (hk.isClosed.preimage av_base_continuous).measurableSet
  have hm₀ : (0 : ℝ) ∈ I := mem_of_mem_nhds h₀
  have hc (t) (ht : t ∈ I) : Continuous (a t) ∧ Continuous (D t) := by
    constructor
    · apply continuous_coinduced_dom.mpr
      rw [continuous_iff_continuousAt]
      exact fun p => (hreg t ht p).1.comp (continuousAt_const.prodMk_nhds continuousAt_id)
    · apply continuous_coinduced_dom.mpr
      rw [continuous_iff_continuousAt]
      exact fun p => (hreg t ht p).2.1.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hcD : ContinuousOn (fun u : ℝ × AVUnit N => D u.1 (avForget u.2))
      (I ×ˢ {p : AVUnit N | p.val.1 ∈ K}) :=
    fun u hu => (hreg u.1 hu.1 u.2).2.1.continuousWithinAt
  obtain ⟨B,hB⟩ := (hI.prod (av_compact hk)).exists_bound_of_continuousOn hcD
  have hb (C : ℝ) : Integrable (S.indicator fun _ => C) μ :=
    (integrableOn_const hm.ne).integrable_indicator hs
  have ha := (av_eventually_integrable hk hm hr hz).self_of_nhds
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := a) (F' := D) h₀
    (Eventually.mono h₀ fun t ht => (hc t ht).1.aestronglyMeasurable) ha
    (hc 0 hm₀).2.aestronglyMeasurable ?_ (hb B) ?_
  · filter_upwards with P t ht
    by_cases hp : P ∈ S
    · have h := hB (t,avRep P) ⟨ht,hp⟩
      dsimp only at h
      rw [av_forget_rep] at h
      rw [indicator_of_mem hp]
      exact h
    · dsimp only [D]
      rw [indicator_of_notMem hp, (hoff t ht P hp).deriv_eq, deriv_const, norm_zero]
  · filter_upwards with P t ht
    have h : DifferentiableAt ℝ (fun s => a s (avForget (avRep P))) t :=
      (hreg t ht (avRep P)).2.2
    rw [av_forget_rep] at h
    exact h.hasDerivAt

end RemovableSingularityLean.LocalGeometry
