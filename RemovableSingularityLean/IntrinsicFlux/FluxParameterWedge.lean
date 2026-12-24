/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadialIncrement
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Joint integrability of the polar wedge

§5. Compute the coefficient with full differentials
on a compact rectangle. Rademacher identifies the slice derivatives
off a null set. The sides of the rectangle are also null.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "D" => fderiv ℝ

/-- Coefficient of dP ∧ dN in the time and angle coordinates. -/
@[expose] noncomputable def fluxParameterWedge (P : Q → Cov) (N : Q → E3) (q : Q) : ℝ :=
  D P q (1,0) (D N q (0,1)) - D P q (0,1) (D N q (1,0))

theorem flux_parameter_measurable (P : Q → Cov) (N : Q → E3) :
    Measurable (fluxParameterWedge P N) := by
  have hev : Continuous (fun p : Cov × E3 => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have he (u v : Q) : Measurable (fun q => D P q u (D N q v)) :=
    hev.measurable.comp ((measurable_fderiv_apply_const ℝ P u).prodMk
      (measurable_fderiv_apply_const ℝ N v))
  exact (he _ _).sub (he _ _)

private theorem flux_parameter_slice {P : Q → Cov} {N : Q → E3} {q : Q}
    (hp : DifferentiableAt ℝ P q) (hn : DifferentiableAt ℝ N q) :
    fluxParameterWedge P N q = fluxSliceWedge P N q.1 q.2 := by
  have ht : HasDerivAt (fun t => (t,q.2)) (1,0) q.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hθ : HasDerivAt (fun θ => (q.1,θ)) (0,1) q.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact congrArg₂ (· - ·)
    (congrArg₂ (fun (v : Cov) (w : E3) => v w)
      (hp.hasFDerivAt.comp_hasDerivAt_of_eq _ ht rfl).deriv.symm
      (hn.hasFDerivAt.comp_hasDerivAt_of_eq _ hθ rfl).deriv.symm)
    (congrArg₂ (fun (v : Cov) (w : E3) => v w)
      (hp.hasFDerivAt.comp_hasDerivAt_of_eq _ hθ rfl).deriv.symm
      (hn.hasFDerivAt.comp_hasDerivAt_of_eq _ ht rfl).deriv.symm)

theorem flux_parameter_wedge {a b c d : ℝ} {P : Q → Cov} {N : Q → E3} {L : ℝ≥0}
    (hP : LipschitzOnWith L P (Icc a b ×ˢ Icc c d))
    (hN : LipschitzOnWith L N (Icc a b ×ˢ Icc c d)) :
    let J := Icc a b ×ˢ Icc c d
    IntegrableOn (fluxParameterWedge P N) J ∧
      (fluxParameterWedge P N =ᵐ[volume.restrict J] fun q => fluxSliceWedge P N q.1 q.2) := by
  intro J
  have hrect : (Ioo a b ×ˢ Ioo c d) =ᵐ[volume] J := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hi : ∀ᵐ q ∂volume.restrict J, J ∈ 𝓝 q := by
    rw [← Measure.restrict_congr_set hrect]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    exact prod_mem_nhds (Icc_mem_nhds hq.1.1 hq.1.2) (Icc_mem_nhds hq.2.1 hq.2.2)
  have hm := flux_parameter_measurable P N
  constructor
  · have hc : IsCompact J := isCompact_Icc.prod isCompact_Icc
    refine Integrable.mono' (integrableOn_const (C := (L : ℝ) * L + L * L)
      hc.measure_lt_top.ne) hm.aestronglyMeasurable ?_
    filter_upwards [hi] with q hq
    have H (u v : Q) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
        ‖D P q u (D N q v)‖ ≤ (L : ℝ) * L := by
      refine ((D P q u).le_opNorm _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) L.coe_nonneg)
      · simpa only [hu,mul_one] using ((D P q).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzOn ℝ hq hP) (norm_nonneg _))
      · simpa only [hv,mul_one] using ((D N q).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzOn ℝ hq hN) (norm_nonneg _))
    have ht : ‖((1,0) : Q)‖ = 1 := by simp [Prod.norm_def]
    have hθ : ‖((0,1) : Q)‖ = 1 := by simp [Prod.norm_def]
    exact (norm_sub_le _ _).trans (add_le_add (H _ _ ht hθ) (H _ _ hθ ht))
  · let _ : (volume : Measure Q).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    filter_upwards [hi,ae_restrict_of_ae (hP.ae_differentiableWithinAt_of_mem (μ := volume)),
      ae_restrict_of_ae (hN.ae_differentiableWithinAt_of_mem (μ := volume))] with q hq hp hn
    exact flux_parameter_slice ((hp (mem_of_mem_nhds hq)).differentiableAt hq)
      ((hn (mem_of_mem_nhds hq)).differentiableAt hq)


end RemovableSingularityLean.IntrinsicFlux
