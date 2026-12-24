/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCircle
public import RemovableSingularityLean.IntrinsicFlux.FluxArcFTC
import Mathlib.Tactic.Linarith

/-!
# Comparison on a single smooth piece of a level

The derivative is bounded by 42 on the open interval. This gives
integrability independently of the pointwise error function, which
enters only in the final estimate of the increment.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory

local notation "E" => ENNReal.ofReal

theorem flux_circle_piece {r u v : ℝ} (hr : 0 < r) (huv : u ≤ v)
    {x e w : ℝ → E3} {h : ℝ → ℝ} (hx : ContinuousOn x (Icc u v))
    (he : ContinuousOn e (Icc u v)) (hw : ContinuousOn w (Icc u v))
    (hd : ∀ t ∈ Ioo u v, HasDerivAt x (w t) t ∧ h t ≤ 14 / r ∧
      ∃ a b : E3, HasDerivAt e ((1/r) • w t + a) t ∧
        HasDerivAt w ((-(1/r)) • e t + b) t ∧ max ‖a‖ ‖b‖ ≤ h t) (T : ℝ) :
    E ‖fluxCircle r (T-v) (x v) (e v) (w v) - fluxCircle r (T-u) (x u) (e u) (w u)‖ ≤
      ∫⁻ t in Ioc u v, E (3*r) * E (h t) := by
  let F := fun t => fluxCircle r (T-t) (x t) (e t) (w t)
  have hc : ContinuousOn F (Icc u v) := by
    have hθ : Continuous (fun t => (T-t)/r) := (continuous_const.sub continuous_id).div_const r
    have hc := (Real.continuous_cos.comp hθ).sub (continuous_const (y := (1 : ℝ)))
    have hs := Real.continuous_sin.comp hθ
    have hcr : ContinuousOn (fun _ => r) (Icc u v) := continuousOn_const
    exact hx.add (hcr.smul ((hc.continuousOn.smul he).add
      (hs.continuousOn.smul hw)))
  have hr' : 0 ≤ 3*r := mul_nonneg (by norm_num) hr.le
  have hF (t) (ht : t ∈ Ioo u v) : HasDerivAt F (deriv F t) t ∧ ‖deriv F t‖ ≤ 3*r*h t := by
    obtain ⟨hxt,_,a,b,het,hwt,hab⟩ := hd t ht
    have hf := flux_circle_deriv hr T hxt het hwt
    refine ⟨hf.differentiableAt.hasDerivAt,?_⟩
    unfold F
    rw [hf.deriv]
    exact (flux_circle_norm hr (T-t) a b).trans (mul_le_mul_of_nonneg_left hab hr')
  have hder (t) (ht : t ∈ Ioo u v) : HasDerivAt F (deriv F t) t ∧ ‖deriv F t‖ ≤ 42 := by
    refine ⟨(hF t ht).1,(hF t ht).2.trans ((mul_le_mul_of_nonneg_left (hd t ht).2.1 hr').trans ?_)⟩
    rw [← mul_div_assoc,div_le_iff₀ hr]
    linarith
  have hinc := (flux_arc_ftc (b := fun _ => 42) huv hc continuousOn_const hder).2
  change E ‖F v - F u‖ ≤ _
  rw [← hinc,ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [← ofReal_norm,← ENNReal.ofReal_mul hr']
  exact ENNReal.ofReal_le_ofReal (hF t ht).2

end RemovableSingularityLean.IntrinsicFlux
