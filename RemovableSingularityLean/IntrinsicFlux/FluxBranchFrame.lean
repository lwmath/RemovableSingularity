/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
import RemovableSingularityLean.IntrinsicFlux.FluxTraceFrame
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# An oriented frame for a smooth minimizing branch

§5. Project the ambient gradient onto the tangent planes
of a local defining function. This gives a differentiable extension
of the radial direction whose tangent trace computes its divergence.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace ContDiff

theorem flux_branch_frame {S : Set E3} {g u s : E3 → ℝ} {γ V : ℝ → E3} {t : ℝ}
    (hs : embedded_surface S) (hg : defines_surface_at 2 g S (γ t))
    (hu : MassUnitAt S γ V t) (hm : ∀ᶠ r in 𝓝 t, γ r ∈ S)
    (hr : ∀ᶠ r in 𝓝 t, gapBaseGradient S u (γ r) = V r)
    (ha : ∀ᶠ y in 𝓝[S] (γ t), s y = u y ∧ fluxDirection S s y = gapBaseGradient S u y ∧
      ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1) :
    let x := γ t
    ∃ E : Fin 2 → E3 → E3, (∀ᶠ r in 𝓝 t, E 0 (γ r) = V r) ∧
      (∀ i, DifferentiableAt ℝ (E i) x) ∧
      fluxHasDiv S (E 0) x (fluxDiv S (fluxDirection S s) x) ∧
      (∀ᶠ y in 𝓝[S] x, Orthonormal ℝ (fun i => E i y)) ∧
      (∀ᶠ y in 𝓝[S] x, ∀ i, ⟪gapLocalNormal g y,E i y⟫ = 0) ∧
      (∀ᶠ y in 𝓝[S] x, (fun i => E i y) = fluxOrientedFrame (gapLocalNormal g y) (E 0 y)) ∧
      (∀ᶠ y in 𝓝[S] x, E 0 y = gapBaseGradient S u y) := by
  intro x
  let N := gapLocalNormal g
  let Y := fun y => gradient u y - ⟪N y,gradient u y⟫ • N y
  let E := fun i y => fluxOrientedFrame (N y) (Y y) i
  have hx : x ∈ S := hu.1
  have hN := gap_local_normal_eventually hg
  have hY : Y =ᶠ[𝓝[S] x] gapBaseGradient S u := by
    filter_upwards [self_mem_nhdsWithin, ha, hN.filter_mono nhdsWithin_le_nhds] with y hy h h'
    exact (higher_gradient_local hs hy h'.2.2.1 (h.2.2.1.differentiableAt (by decide))).symm
  have he : ∀ᶠ y in 𝓝[S] x, Orthonormal ℝ (fun i => E i y) ∧ ∀ i, ⟪N y,E i y⟫ = 0 := by
    filter_upwards [ha, hY, hN.filter_mono nhdsWithin_le_nhds] with y h h' hn
    have hu' : ‖Y y‖ = 1 := by rw [h', h.2.2.2]
    have hn' : ‖N y‖ = 1 := hn.2.1
    have ho : ⟪N y,Y y⟫ = 0 := by
      unfold Y
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn', one_pow,
        mul_one, sub_self]
    exact flux_oriented_frame hn' hu' ho
  have hdN : DifferentiableAt ℝ N x := hN.self_of_nhds.1.differentiableAt one_ne_zero
  have hdu : ContDiffAt ℝ 2 u x := (ha.self_of_nhdsWithin hx).2.2.1
  have hgrad : ContDiffAt ℝ 1 (gradient u) x :=
    (toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hdu.fderiv_right (m := 1) (by decide))
  have hd := hgrad.differentiableAt one_ne_zero
  have hdY : DifferentiableAt ℝ Y x := hd.sub ((hdN.inner ℝ hd).smul hdN)
  have hdE (i) : DifferentiableAt ℝ (E i) x := by
    fin_cases i
    · exact hdY
    exact (tubeCrossL.differentiableAt.comp x hdN).clm_apply hdY
  refine ⟨E, ?_, hdE, ?_, he.mono fun _ h => h.1, he.mono fun _ h => h.2,
    Eventually.of_forall fun _ => rfl, hY⟩
  · have hγ : Tendsto γ (𝓝 t) (𝓝[S] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu.2.2.1.continuousAt,hm⟩
    filter_upwards [hγ.eventually hY,hr] with r h h'
    exact h.trans h'
  let b := fun i => E i x
  obtain ⟨hb,ho⟩ := he.self_of_nhdsWithin hx
  obtain ⟨_,hn,_,hk⟩ := hN.self_of_nhds
  have ht (i) : b i ∈ tangentConeAt ℝ S x := by
    rw [gap_tangentConeAt_eq hx hg hn (fun z => (hk z).mp), SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact ho i
  let a := ∑ i, ⟪fderiv ℝ Y x (b i),b i⟫
  have hdiv {e : E3 → E3} (h : Y =ᶠ[𝓝[S] x] e) : fluxHasDiv S e x a := by
    refine ⟨hx, ⟨Y,hdY,h⟩, ⟨b,hb,ht⟩, ?_⟩
    intro Z hZ hz c hc hct
    have hz' : HasFDerivWithinAt Z (fderiv ℝ Y x) S x :=
      hdY.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
        (hz.trans h.symm) ((hz.trans h.symm).self_of_nhdsWithin hx)
    rw [flux_trace_frame hs hx hc hct hb ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hZ.hasFDerivAt.hasFDerivWithinAt.unique_on hz' (ht i)]
  have heq : Y =ᶠ[𝓝[S] x] fluxDirection S s := hY.trans (ha.mono fun _ h => h.2.1.symm)
  rw [(hdiv heq).eq]
  exact hdiv (e := E 0) .rfl

end RemovableSingularityLean.IntrinsicFlux
