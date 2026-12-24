/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Radial integration by parts for a covector and a vector

§5. The scalar pairing is Lipschitz on the segment. Its
almost-everywhere product rule transfers one radial derivative from
the normal difference to the covector.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped NNReal

variable {a b : ℝ} {P : ℝ → E3 →L[ℝ] ℝ} {N : ℝ → E3} {L : ℝ≥0}

private theorem flux_radial_pairing (hab : a ≤ b) (hP : LipschitzOnWith L P (Icc a b))
    (hN : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 N t) :
    AbsolutelyContinuousOnInterval (fun t => P t (N t)) a b ∧
      (fun t => deriv (fun u => P u (N u)) t - P t (deriv N t)) =ᵐ[volume.restrict (uIoc a b)]
        (fun t => deriv P t (N t)) := by
  constructor
  · have hc : ContDiffOn ℝ 1 N (Icc a b) := fun t ht => (hN t ht).contDiffWithinAt
    obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
    have hpair := hP.prodMk hK
    have he : ContDiff ℝ 1 (fun z : (E3 →L[ℝ] ℝ) × E3 => z.1 z.2) :=
      contDiff_fst.clm_apply contDiff_snd
    obtain ⟨M,hM⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_Icc.image_of_continuousOn hpair.continuousOn)
      he.locallyLipschitz.locallyLipschitzOn
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := M * max L K)
    rw [uIcc_of_le hab]
    exact hM.comp hpair (mapsTo_image _ _)
  · rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hP.ae_differentiableWithinAt_of_mem (μ := volume)] with t h ht
    have hm := Ioo_subset_Icc_self ht
    have hd := (h hm).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    exact (congrArg (· - P t (deriv N t))
      (deriv_clm_apply hd ((hN t hm).differentiableAt one_ne_zero))).trans (add_sub_cancel_right _ _)

theorem flux_radial_parts_integrable (hab : a ≤ b) (hP : LipschitzOnWith L P (Icc a b))
    (hN : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 N t) :
    IntervalIntegrable (fun t => P t (deriv N t)) volume a b ∧
      IntervalIntegrable (fun t => deriv P t (N t)) volume a b := by
  obtain ⟨hc,he⟩ := flux_radial_pairing hab hP hN
  have hd : ContinuousOn (deriv N) (Icc a b) := fun t ht =>
    ((hN t ht).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
      |>.continuousWithinAt
  have hi := (hP.continuousOn.clm_apply hd).intervalIntegrable_of_Icc (μ := volume) hab
  exact ⟨hi,(hc.intervalIntegrable_deriv.sub hi).congr_ae he⟩

theorem flux_radial_parts (hab : a ≤ b) (hP : LipschitzOnWith L P (Icc a b))
    (hN : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 N t) :
    (∫ t in a..b, P t (deriv N t)) = P b (N b) - P a (N a) - ∫ t in a..b, deriv P t (N t) := by
  obtain ⟨hc,he⟩ := flux_radial_pairing hab hP hN
  have hi := (flux_radial_parts_integrable hab hP hN).1
  have h := intervalIntegral.integral_congr_ae_restrict he
  rw [intervalIntegral.integral_sub hc.intervalIntegrable_deriv hi, hc.integral_deriv_eq_sub] at h
  rw [← h, sub_sub_cancel]

end RemovableSingularityLean.IntrinsicFlux
