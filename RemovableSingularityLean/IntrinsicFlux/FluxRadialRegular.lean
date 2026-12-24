/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadialChange
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Regularity of a radial form on a rectangle

§5. The radial derivative of the normal is a continuous
column of its differential. Rademacher's theorem and Fubini give the
angular derivative of the covector on almost every radial slice.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

theorem flux_radial_regular {P : Q → Cov} {N : Q → E3} {a b c d : ℝ} {L : ℝ≥0}
    (hp : LipschitzOnWith L P (Icc a b ×ˢ Icc c d))
    (hn : ∀ z ∈ Icc a b ×ˢ Icc c d, ContDiffAt ℝ 1 N z) :
    ContinuousOn (fluxRadialForm P N) (Icc a b ×ˢ Icc c d) ∧
      ∀ t ∈ Icc a b, ∀ θ ∈ Ioo c d, DifferentiableAt ℝ (fun φ => N (t,φ)) θ ∧
        ContinuousAt (fun φ => deriv (fun u => N (u,φ)) t) θ := by
  let V := fun q : Q => deriv (fun u => N (u,q.2)) q.1
  have hv : ContinuousOn V (Icc a b ×ˢ Icc c d) := by
    have hc : ContinuousOn (fun q => fderiv ℝ N q (1,0)) (Icc a b ×ˢ Icc c d) :=
      fun q hq => (((hn q hq).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
    refine hc.congr fun q hq => ?_
    have hr : HasDerivAt (fun u => (u,q.2)) (1,0) q.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact (((hn q hq).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt q.1 hr).deriv
  refine ⟨hp.continuousOn.clm_apply hv, ?_⟩
  intro t ht θ hθ
  have hd := (hn (t,θ) ⟨ht,Ioo_subset_Icc_self hθ⟩).differentiableAt one_ne_zero
  refine ⟨hd.comp θ (f := fun φ => (t,φ)) ((differentiableAt_const _).prodMk
    differentiableAt_id), ?_⟩
  have hc : ContinuousOn (fun φ => V (t,φ)) (Icc c d) :=
    hv.comp (f := fun φ => (t,φ)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ hφ => ⟨ht,hφ⟩)
  exact hc.continuousAt (Icc_mem_nhds hθ.1 hθ.2)

theorem flux_angular_ae {P : Q → Cov} {a b c d : ℝ} {L : ℝ≥0}
    (hp : LipschitzOnWith L P (Icc a b ×ˢ Icc c d)) :
    ∀ᵐ θ : ℝ, θ ∈ Ioo c d → ∀ᵐ t : ℝ, t ∈ Ioo a b →
      DifferentiableAt ℝ (fun φ => P (t,φ)) θ := by
  let _ : (volume : Measure Q).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let J := Icc a b ×ˢ Icc c d
  have hd : ∀ᵐ q ∂(volume.prod volume : Measure Q), q ∈ J → DifferentiableWithinAt ℝ P J q :=
    hp.ae_differentiableWithinAt_of_mem
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd)] with θ h hθ
  filter_upwards [h] with t hd' ht
  have hJ : J ∈ 𝓝 (t,θ) := prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (Icc_mem_nhds hθ.1 hθ.2)
  exact ((hd' (mem_of_mem_nhds hJ)).differentiableAt hJ).comp θ (f := fun φ => (t,φ))
    ((differentiableAt_const _).prodMk differentiableAt_id)

end RemovableSingularityLean.IntrinsicFlux
