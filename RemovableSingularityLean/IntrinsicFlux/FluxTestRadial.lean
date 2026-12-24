/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The radial derivative of a test in parameter measure

§5. The derivative on each ray agrees almost
everywhere with the radial column of the full differential.
The Lipschitz estimate controls its joint integral.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped NNReal

local notation "Q" => ℝ × ℝ

theorem flux_test_radial {a b c d : ℝ} {f : Q → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc a b ×ˢ Icc c d)) :
    let J := Icc a b ×ˢ Icc c d
    IntegrableOn (fun q : Q => deriv (fun t => f (t,q.2)) q.1) J ∧
      ((fun q : Q => deriv (fun t => f (t,q.2)) q.1) =ᵐ[volume.restrict J]
        fun q => fderiv ℝ f q (1,0)) := by
  intro J
  have hrect : (Ioo a b ×ˢ Ioo c d) =ᵐ[volume] J := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hi : ∀ᵐ q ∂volume.restrict J, J ∈ 𝓝 q := by
    rw [← Measure.restrict_congr_set hrect]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    exact prod_mem_nhds (Icc_mem_nhds hq.1.1 hq.1.2) (Icc_mem_nhds hq.2.1 hq.2.2)
  have hc : IsCompact J := isCompact_Icc.prod isCompact_Icc
  have hh : IntegrableOn (fun q => fderiv ℝ f q (1,0)) J := by
    refine Integrable.mono' (integrableOn_const (C := (L : ℝ)) hc.measure_lt_top.ne)
      (measurable_fderiv_apply_const ℝ f (1,0)).aestronglyMeasurable ?_
    filter_upwards [hi] with q hq
    have hu : ‖((1,0) : Q)‖ = 1 := by simp [Prod.norm_def]
    simpa only [hu,mul_one] using ((fderiv ℝ f q).le_of_opNorm_le
      (norm_fderiv_le_of_lipschitzOn ℝ hq hf) (1,0))
  suffices he : (fun q : Q => deriv (fun t => f (t,q.2)) q.1) =ᵐ[volume.restrict J]
      fun q => fderiv ℝ f q (1,0) from ⟨hh.congr he.symm,he⟩
  let _ : (volume : Measure Q).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  filter_upwards [hi,ae_restrict_of_ae (hf.ae_differentiableWithinAt_of_mem (μ := volume))]
    with q hq hd
  have ht : HasDerivAt (fun t => (t,q.2)) (1,0) q.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have h := (hd (mem_of_mem_nhds hq)).differentiableAt hq
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq _ ht rfl).deriv

end RemovableSingularityLean.IntrinsicFlux
