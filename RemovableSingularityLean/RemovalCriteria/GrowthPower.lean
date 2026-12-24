/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthUpper
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic areas of a surface near the puncture

§3. Use the half-open annuli of the paper. Apply the
punctured-ball bound at twice the outer radius, so no assertion about
the area of spheres is needed.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Real
open scoped Topology

open Metric Set MeasureTheory
open scoped ENNReal

@[expose] noncomputable def growthRadius (j : ℕ) : ℝ :=
  exp (-((j : ℝ) * log 2))

@[expose] noncomputable def growthAnnulus (j : ℕ) : Set E3 :=
  {x | growthRadius j / 2 < ‖x‖ ∧ ‖x‖ ≤ growthRadius j}

@[expose] noncomputable def growthArea (S : Set E3) (j : ℕ) : ℝ :=
  exp (2 * ((j : ℝ) * log 2)) * ((surfaceMeasure E3).restrict S).real (growthAnnulus j)

theorem growth_area_nonneg (S : Set E3) (j : ℕ) : 0 ≤ growthArea S j :=
  mul_nonneg (exp_pos _).le measureReal_nonneg

theorem growth_radius_zero : Tendsto growthRadius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos one_lt_two)),
    Eventually.of_forall fun _ => exp_pos _⟩

theorem growth_power {S : Set E3} {σ K : ℝ} (hσ : σ < 2)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ((surfaceMeasure E3).restrict S) (ball 0 r \ {0}) < ⊤ ∧
      ((surfaceMeasure E3).restrict S).real (ball 0 r \ {0}) ≤ K * r ^ σ) :
    IsBoundedUnder (· ≤ ·) atTop (dyadicRate (growthArea S)) ∧
    limsup (dyadicRate (growthArea S)) atTop ≤ 2 - σ := by
  refine growth_rate_upper (C := K * (2 : ℝ) ^ σ) (growth_area_nonneg S)
    (sub_nonneg.mpr hσ.le) ?_
  have ht : Tendsto (fun j => 2 * growthRadius j) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun _ => mul_pos zero_lt_two
      (exp_pos _)⟩
    simpa only [mul_zero] using (tendsto_nhdsWithin_iff.mp growth_radius_zero).1.const_mul 2
  filter_upwards [ht.eventually h] with j hj
  have hr : 0 < growthRadius j := exp_pos _
  have sub : growthAnnulus j ⊆ ball 0 (2 * growthRadius j) \ {(0:E3)} := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := hx
    exact ⟨mem_ball_zero_iff.mpr (by linarith only [h₂,hr]),
      show x ≠ 0 from norm_pos_iff.mp ((half_pos hr).trans h₁)⟩
  have hh := (measureReal_mono sub hj.1.ne).trans hj.2
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_
  rw [Real.mul_rpow zero_le_two hr.le]
  unfold growthRadius
  rw [← Real.exp_mul,show (2 - σ) * (j * log 2) =
    2 * (j * log 2) + -(j * log 2) * σ by ring,exp_add]
  ring

end RemovableSingularityLean.RemovalCriteria
