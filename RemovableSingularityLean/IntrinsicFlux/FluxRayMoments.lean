/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCellTurn
import RemovableSingularityLean.IntrinsicFlux.FluxTrace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# Nonnegative integrals along a minimizing ray

§5. On the open interval the error has a
continuous representative up to both ends. Use this to prove integrability
before converting the real inequality. The radial derivative comparison
is needed only almost everywhere. Keep the inner endpoint term for
the trace estimate on the core circle.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ


/-- Energy density for the intrinsic flux estimates on the surface. -/
@[expose] noncomputable def fluxEnergy (S : Set E3) (f : E3 → ℝ) (x : E3) : ℝ≥0∞ :=
  E (‖gapBaseGradient S f x‖ ^ 2 + (1 + gapBaseCurvature S x ^ 2) * f x ^ 2)

theorem flux_ray_moments {S : Set E3} {s f : E3 → ℝ} {γ : ℝ → E3}
    {l T C : ℝ} {L : ℝ≥0} {j v : ℝ → ℝ}
    (hl : 0 < l) (ht : l ≤ T) (hC : 0 ≤ C)
    (hj : ContinuousOn j (Icc l T)) (hpos : ∀ t ∈ Icc l T, 0 ≤ j t)
    (hf : LipschitzOnWith L (f ∘ γ) (Icc l T))
    (hk : ContinuousOn (fun t => gapBaseCurvature S (γ t)) (Icc l T))
    (hv : ContinuousOn v (Icc l T))
    (he : ∀ t ∈ Ioo l T, s (γ t) = l + t ∧ fluxError S s (γ t) = v t)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc l T), |deriv (f ∘ γ) t| ≤ ‖gapBaseGradient S f (γ t)‖)
    (hr :
      let u := fluxError S s
      f (γ l) ^ 2 * (j l / l) +
        (∫ t in l..T, j t * (f (γ t) ^ 2 * (|u (γ t)| / s (γ t) + u (γ t) ^ 2))) ≤
        C * ∫ t in l..T, j t * ((deriv (f ∘ γ) t)^2 +
          (1 + gapBaseCurvature S (γ t) ^ 2) * f (γ t) ^ 2)) :
    E (f (γ l) ^ 2 * (j l / l)) ≤
      E C * (∫⁻ t in Ioc l T, fluxEnergy S f (γ t) * E (j t)) ∧
    (∫⁻ t in Ioc l T, fluxMoments S s f (γ t) * E (j t)) ≤
      E C * ∫⁻ t in Ioc l T, fluxEnergy S f (γ t) * E (j t) := by
  let w := fun t => f (γ t) ^ 2 * (|v t| / (l+t) + v t ^ 2)
  let b := fun t => (1 + gapBaseCurvature S (γ t) ^ 2) * f (γ t) ^ 2
  let a := fun t => deriv (f ∘ γ) t ^ 2 + b t
  have hw : ContinuousOn w (Icc l T) := (hf.continuousOn.pow 2).mul
    ((hv.abs.div (continuousOn_const.add continuousOn_id)
      (fun _ h => (add_pos hl (hl.trans_le h.1)).ne')).add (hv.pow 2))
  have hb : ContinuousOn b (Icc l T) :=
    (continuousOn_const.add (hk.pow 2)).mul (hf.continuousOn.pow 2)
  have iw : IntegrableOn (fun t => j t * w t) (Ioc l T) :=
    (hj.mul hw).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ia : IntegrableOn (fun t => j t * a t) (Ioc l T) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact ((flux_radial_integrable ht hf).add (hb.intervalIntegrable_of_Icc ht)).continuousOn_mul
      (by rwa [uIcc_of_le ht])
  have hw0 (t) (h : t ∈ Ioc l T) : 0 ≤ w t := by
    have := hl.trans h.1
    unfold w
    positivity
  have ha0 (t) : 0 ≤ a t := by
    unfold a b
    positivity
  have hw' : 0 ≤ᵐ[volume.restrict (Ioc l T)] fun t => j t * w t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t h =>
      mul_nonneg (hpos t (Ioc_subset_Icc_self h)) (hw0 t h)
  have hi : f (γ l) ^ 2 * (j l / l) + (∫ t in Ioc l T, j t * w t) ≤
      C * ∫ t in Ioc l T, j t * a t := by
    rw [← intervalIntegral.integral_of_le ht,← intervalIntegral.integral_of_le ht]
    refine le_trans (le_of_eq (congrArg (fun z : ℝ => f (γ l) ^ 2 * (j l / l) + z) ?_)) hr
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le ht]
    intro t h
    simp only [w,(he t h).1,(he t h).2]
  have hi' := ENNReal.ofReal_le_ofReal hi
  rw [ENNReal.ofReal_add (mul_nonneg (sq_nonneg _)
      (div_nonneg (hpos l (left_mem_Icc.mpr ht)) hl.le)) (integral_nonneg_of_ae hw'),
    ENNReal.ofReal_mul hC,ofReal_integral_eq_lintegral_ofReal iw hw',
    ofReal_integral_eq_lintegral_ofReal ia
      ((ae_restrict_mem measurableSet_Ioc).mono fun t h =>
        mul_nonneg (hpos t (Ioc_subset_Icc_self h)) (ha0 t))] at hi'
  have hg : E C * (∫⁻ t in Ioc l T, E (j t * a t)) ≤
      E C * ∫⁻ t in Ioc l T, fluxEnergy S f (γ t) * E (j t) := by
    refine mul_le_mul_right ?_ _
    apply lintegral_mono_ae
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioc] with t hh h
    rw [ENNReal.ofReal_mul (hpos t (Ioc_subset_Icc_self h)),mul_comm]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (add_le_add_left ?_ _)) _
    exact sq_le_sq.mpr (hh.trans (le_abs_self _))
  have he' := hi'.trans hg
  refine ⟨le_trans le_self_add he', le_trans (le_of_eq ?_) (le_trans le_add_self he')⟩
  apply lintegral_congr_ae
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t h
  simp only [fluxMoments,(he t h).1,(he t h).2,w,
    ENNReal.ofReal_mul (hpos t (Ioo_subset_Icc_self h)),mul_comm]

end RemovableSingularityLean.IntrinsicFlux
