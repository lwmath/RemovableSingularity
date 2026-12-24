/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeak
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear scaling of an interior Lᵖ bound from an integer moment

§2. A bound for the individual continuous field supplies
integrability. Only the uniform moment enters the final estimate.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
open scoped ENNReal

theorem nh_offset_lp {F : Type*} [NormedAddCommGroup F]
    {f : Plane → F} {r p b C : ℝ} {n : ℕ}
    (hp : 0 < p) (hpn : p ≤ n) (hb : 0 < b) (hC : 0 ≤ C)
    (hc : ContinuousOn f (ball 0 r)) (hB : ∃ B : ℝ, ∀ x ∈ ball (0 : Plane) r, ‖f x‖ ≤ B)
    (hm : (∫ x in ball 0 r, ‖f x‖ ^ n) ≤ C * b ^ n) :
    let μ := volume.restrict (ball (0 : Plane) r)
    MemLp f (ENNReal.ofReal p) μ ∧ lpNorm f (ENNReal.ofReal p) μ ≤
      (C ^ (n : ℝ)⁻¹ * μ.real univ ^ (1 / p - 1 / (n : ℝ))) * b := by
  intro μ
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  obtain ⟨B,hB⟩ := hB
  have hf : MemLp f n μ := MemLp.of_bound
    (hc.aestronglyMeasurable measurableSet_ball) B (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hB x hx)
  have hpn' : ENNReal.ofReal p ≤ n :=
    (ENNReal.ofReal_le_ofReal hpn).trans_eq (ENNReal.ofReal_natCast n)
  have hn : (n : ℝ≥0∞) ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp) hpn').ne'
  have hn' : n ≠ 0 := by exact_mod_cast hn
  have hd : 0 ≤ 1 / p - 1 / (n : ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le hp hpn)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpn' hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_natCast] at h
  have hq := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hd (measure_ne_top μ _))) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm, toReal_eLpNorm] at hq
  refine ⟨hf.mono_exponent hpn', hq.trans ?_⟩
  rw [mul_right_comm _ _ b]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [lpNorm_eq_integral_norm_rpow_toReal hn (by simp) hf.aestronglyMeasurable,
    ENNReal.toReal_natCast]
  simp_rw [Real.rpow_natCast]
  refine (Real.rpow_le_rpow (by positivity) hm (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq ?_
  rw [Real.mul_rpow hC (by positivity), Real.pow_rpow_inv_natCast hb.le hn']

end RemovableSingularityLean.LocalGeometry
