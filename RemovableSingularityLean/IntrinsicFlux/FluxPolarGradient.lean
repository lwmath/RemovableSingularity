/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFan
import RemovableSingularityLean.IntrinsicFlux.FluxGradient
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Measure

/-!
# Radial derivative of a locally Lipschitz surface test

§5. Apply Rademacher on open neighborhoods in the polar
strip. A local inverse gives a relative differential on the surface.
Its pairing with the unit radial velocity only uses the tangent part.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped Real NNReal RealInnerProductSpace

local notation "Q" => ℝ × ℝ

private theorem flux_polar_differentiable {S : Set E3} {P : Q → E3} {f : E3 → ℝ} {J : Set Q}
    (hm : MeasurableSet J) (hf : LocallyLipschitzOn S f)
    (hP : ∀ q ∈ J, ContDiffAt ℝ 1 P q ∧ ∀ᶠ z in 𝓝 q, P z ∈ S) :
    ∀ᵐ q ∂volume.restrict J, DifferentiableAt ℝ (f ∘ P) q := by
  have hl (q) (hq : q ∈ J) : ∃ (K : ℝ≥0) (U : Set Q), U ∈ 𝓝 q ∧
      LipschitzOnWith K (f ∘ P) U := by
    obtain ⟨hc,hs⟩ := hP q hq
    obtain ⟨L,V,hV,hL⟩ := hf hs.self_of_nhds
    obtain ⟨M,W,hW,hM⟩ := hc.exists_lipschitzOnWith
    have ht : Tendsto P (𝓝 q) (𝓝[S] (P q)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt,hs⟩
    exact ⟨L*M,W ∩ P ⁻¹' V,inter_mem hW (ht hV),
      hL.comp (hM.mono inter_subset_left) (fun _ h => h.2)⟩
  choose! K U hU hK using hl
  have hn : ∀ q ∈ J, interior (U q) ∈ 𝓝[J] q :=
    fun q hq => mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (hU q hq))
  obtain ⟨T,hT,hcount,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hn
  let _ : (volume : Measure Q).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hd : ∀ᵐ q ∂volume, ∀ z ∈ T, q ∈ U z → DifferentiableWithinAt ℝ (f ∘ P) (U z) q :=
    (ae_ball_iff hcount).mpr fun z hz => (hK z (hT hz)).ae_differentiableWithinAt_of_mem
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hd] with q hq h
  obtain ⟨z,hz,hqz⟩ := mem_iUnion₂.mp (hcov hq)
  exact (h z hz (interior_subset hqz)).differentiableAt (mem_interior_iff_mem_nhds.mp hqz)

theorem flux_polar_gradient {S : Set E3} {d δ : ℝ} {A : Q → E3 × E3} {f : E3 → ℝ} {J : Set Q}
    (hs : embedded_surface S) (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (hm : MeasurableSet J) (hsub : J ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π)
    (hf : LocallyLipschitzOn S f)
    (hreg : ∀ q ∈ J, ∃ G : E3 → Q, G (A q).1 = q ∧ ContDiffAt ℝ 1 G (A q).1 ∧
      ∀ᶠ y in 𝓝[S] (A q).1, (A (G y)).1 = y) :
    ∀ᵐ q ∂volume.restrict J, DifferentiableWithinAt ℝ f S (A q).1 ∧
      |deriv (fun t => f (A (t,q.2)).1) q.1| ≤ ‖gapBaseGradient S f (A q).1‖ := by
  let P := fun q => (A q).1
  have ht (q) (hq : q ∈ J) : q.1 ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans (hsub hq).1.1,(hsub hq).1.2⟩
  have hP (q) (hq : q ∈ J) : ContDiffAt ℝ 1 P q ∧ ∀ᶠ z in 𝓝 q, P z ∈ S := by
    refine ⟨(hA.position (ht q hq) q.2).1,?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem
      (ht q hq))] with z hz
    exact (hA z.1 hz z.2).1.1
  filter_upwards [ae_restrict_mem hm,flux_polar_differentiable hm hf hP] with q hq hd
  have hx : P q ∈ S := (hP q hq).2.self_of_nhds
  have hdiff : DifferentiableWithinAt ℝ f S (P q) := by
    obtain ⟨G,hG,hc,hi⟩ := hreg q hq
    have hd' : DifferentiableAt ℝ (f ∘ P) (G (A q).1) := by rwa [hG]
    have hh := hd'.comp (P q) (hc.differentiableAt one_ne_zero)
    exact hh.differentiableWithinAt.congr_of_eventuallyEq_of_mem
      (hi.mono fun _ hy => (congrArg f hy).symm) hx
  refine ⟨hdiff,?_⟩
  let γ := fun t => (A (t,q.2)).1
  obtain ⟨_,_,hS,hγ,_,_⟩ := hA.position (ht q hq) q.2
  have he := hdiff.hasFDerivWithinAt.comp_hasDerivAt q.1 hγ hS
  have hv : (A q).2 ∈ tangentConeAt ℝ S (P q) :=
    flux_tangent hs ⟨γ,q.1,rfl,hγ,hS⟩
  obtain ⟨g,hg,hN⟩ := exists_tangent_equation hs hx
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  rw [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp),SetLike.mem_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
  have hid : ⟪gapBaseGradient S f (P q),(A q).2⟫ = deriv (f ∘ γ) q.1 := by
    rw [gapBaseGradient,gapTangentialGradient,hN,NormedSpace.normalize,hn,inv_one,one_smul,
      inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero,
      inner_gradientWithin_left,he.deriv]
  change |deriv (f ∘ γ) q.1| ≤ ‖gapBaseGradient S f (P q)‖
  rw [← hid]
  have hu : ‖(A q).2‖ = 1 := (hA _ (ht q hq) q.2).1.2.1
  exact (abs_real_inner_le_norm _ _).trans (by rw [hu,mul_one])

end RemovableSingularityLean.IntrinsicFlux
