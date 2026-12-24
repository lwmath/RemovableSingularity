/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Variation of a covector evaluated on a fixed vector

§5. Along the position and normal pair, the speed
is at most one plus the bound for the normal derivative. Integrate
the derivative of the scalar evaluation on the closed arc.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal ContDiff

theorem flux_covector_ftc {γ N : ℝ → E3} {b : ℝ → ℝ} {a c L : ℝ}
    {β : E3 × E3 → E3 →L[ℝ] ℝ} (hac : a ≤ c) (hL : 0 ≤ L)
    (hβ : ContDiff ℝ ∞ β) (hγ : ContinuousOn γ (Icc a c))
    (hn : ContinuousOn N (Icc a c)) (hb : ContinuousOn b (Icc a c))
    (hd : ∀ t ∈ Ioo a c, ∃ v w, HasDerivAt γ v t ∧ HasDerivAt N w t ∧
      ‖v‖ = 1 ∧ ‖w‖ ≤ b t ∧ ‖fderiv ℝ β (γ t,N t)‖ ≤ L) (z : E3) :
    ENNReal.ofReal |β (γ c,N c) z - β (γ a,N a) z| ≤
      ∫⁻ t in Ioc a c, ENNReal.ofReal (L * ‖z‖) * ENNReal.ofReal (1 + b t) := by
  let F := fun t => β (γ t,N t) z
  have hc : ContinuousOn F (Icc a c) :=
    (hβ.continuous.comp_continuousOn (hγ.prodMk hn)).clm_apply continuousOn_const
  have hF (t) (ht : t ∈ Ioo a c) :
      HasDerivAt F (deriv F t) t ∧ ‖deriv F t‖ ≤ L * ‖z‖ * (1 + b t) := by
    obtain ⟨v,w,hv,hw,hv',hw',hbound⟩ := hd t ht
    let D := fderiv ℝ β (γ t,N t)
    have hder : HasDerivAt F (D (v,w) z) t := by
      have h := (hβ.differentiable (by simp) (γ t,N t)).hasFDerivAt
      simpa only [F,D,Function.comp_apply,map_zero,add_zero] using
        (h.comp_hasDerivAt t (f := fun u => (γ u,N u)) (hv.prodMk hw)).clm_apply
          (hasDerivAt_const t z)
    have hp : ‖(v,w)‖ ≤ 1 + b t := by
      rw [Prod.norm_def]
      exact max_le (hv'.trans_le (le_add_of_nonneg_right ((norm_nonneg _).trans hw')))
        (hw'.trans (le_add_of_nonneg_left zero_le_one))
    rw [hder.deriv]
    refine ⟨hder,((D (v,w)).le_opNorm z).trans ?_⟩
    rw [mul_right_comm L]
    exact mul_le_mul_of_nonneg_right ((D.le_opNorm _).trans
      (mul_le_mul hbound hp (norm_nonneg _) hL)) (norm_nonneg _)
  have hm : ∀ᵐ t ∂volume.restrict (Ioc a c), t ∈ Ioo a c := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hmaj : ContinuousOn (fun t => L * ‖z‖ * (1 + b t)) (Icc a c) :=
    continuousOn_const.mul (continuousOn_const.add hb)
  have hi : IntegrableOn (deriv F) (Ioc a c) :=
    Integrable.mono' (hmaj.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (stronglyMeasurable_deriv F).aestronglyMeasurable (hm.mono fun t ht => (hF t ht).2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac hc
    (fun t ht => (hF t ht).1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mpr hi)
  change ENNReal.ofReal |F c - F a| ≤ _
  rw [← he,intervalIntegral.integral_of_le hac,← Real.norm_eq_abs,ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [hm] with t ht
  rw [← ofReal_norm,← ENNReal.ofReal_mul (mul_nonneg hL (norm_nonneg z))]
  exact ENNReal.ofReal_le_ofReal (hF t ht).2

end RemovableSingularityLean.IntrinsicFlux
