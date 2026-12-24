/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeak
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Positivity

/-!
# Planar Lᵖ estimates for bounded terms and Hessian moments

§2. An integer moment above p suffices on the interior disk.
The a priori bound obtained from continuity on the larger disk
is used only for integrability, so it does not enter the constants.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
open scoped ENNReal

variable {f : E → ℝ} {r p K : ℝ}

theorem dt_lp_bounded (q : ℝ≥0∞) (hc : ContinuousOn f (ball 0 r))
    (hb : ∀ x ∈ ball (0 : E) r, |f x| ≤ K) :
    let μ := volume.restrict (ball (0 : E) r)
    MemLp f q μ ∧ lpNorm f q μ ≤ lpNorm (fun _ : E => K) q μ := by
  intro μ
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hm : AEStronglyMeasurable f μ := hc.aestronglyMeasurable measurableSet_ball
  have ha : ∀ᵐ x ∂μ, ‖f x‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs]
    exact hb x hx
  refine ⟨MemLp.of_bound hm K ha, ?_⟩
  exact ENNReal.toReal_mono (memLp_const K).eLpNorm_ne_top
    (eLpNorm_mono_ae_real (g := fun _ => K) hm ha)

theorem dt_lp_moment {n : ℕ} (hp : 0 < p) (hpn : p ≤ n)
    (hc : ContinuousOn f (closedBall 0 r)) (hm : (∫ x in ball 0 r, |f x| ^ n) ≤ K) :
    let μ := volume.restrict (ball (0 : E) r)
    MemLp f (ENNReal.ofReal p) μ ∧ lpNorm f (ENNReal.ofReal p) μ ≤
      K ^ (n : ℝ)⁻¹ * μ.real univ ^ (1 / p - 1 / (n : ℝ)) := by
  intro μ
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  have hf : MemLp f n μ := (dt_lp_bounded n (hc.mono ball_subset_closedBall)
    (fun x hx => by rw [← Real.norm_eq_abs]; exact hC x (ball_subset_closedBall hx))).1
  have hpn' : ENNReal.ofReal p ≤ n :=
    (ENNReal.ofReal_le_ofReal hpn).trans_eq (ENNReal.ofReal_natCast n)
  have hn : (n : ℝ≥0∞) ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp) hpn').ne'
  have hd : 0 ≤ 1 / p - 1 / (n : ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le hp hpn)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpn' hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_natCast] at h
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hd (measure_ne_top μ _))) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm, toReal_eLpNorm] at hb
  refine ⟨hf.mono_exponent hpn', hb.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal hn (by simp) hf.aestronglyMeasurable,
    ENNReal.toReal_natCast]
  simp_rw [Real.norm_eq_abs, Real.rpow_natCast]
  exact Real.rpow_le_rpow (by positivity) hm (by positivity)

end RemovableSingularityLean.LocalGeometry
