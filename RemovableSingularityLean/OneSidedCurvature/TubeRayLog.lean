/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Integrating the reciprocal distance on the final arc

§4. The arc starts half a height scale beyond the
last crossing. Its logarithmic cost depends only on the radius ratio.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


theorem tube_ray_log {v s t R : ℝ} (ht : 0 < t) (hR : 2 ≤ R) (hv : v + t ≤ s)
    (hs : s - v ≤ R * t) :
    IntegrableOn (fun u => (u - v)⁻¹) (Ioc (v + t / 2) s) volume ∧
    (∫ u in Ioc (v + t / 2) s, (u - v)⁻¹) ≤ 1 + Real.log R := by
  have ha : v + t / 2 ≤ s := by linarith
  have hpos (u) (hu : u ∈ Icc (v + t / 2) s) : 0 < u - v := by linarith [hu.1]
  have hc : ContinuousOn (fun u => (u - v)⁻¹) (Icc (v + t / 2) s) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun u hu => (hpos u hu).ne')
  have hd (u) (hu : u ∈ Icc (v + t / 2) s) :
      HasDerivAt (fun x => Real.log (x - v)) ((u - v)⁻¹) u := by
    simpa only [one_div] using (((hasDerivAt_id' u).sub_const v).log (hpos u hu).ne')
  refine ⟨hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_⟩
  rw [← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hd u (by rwa [uIcc_of_le ha] at hu)) (hc.intervalIntegrable_of_Icc ha),
    add_sub_cancel_left,← Real.log_div (by linarith) (by positivity)]
  have hr : 0 < R := by linarith
  have hratio : (s - v) / (t / 2) ≤ 2 * R := by field_simp; linarith
  refine (Real.log_le_log (div_pos (by linarith) (by positivity)) hratio).trans ?_
  rw [Real.log_mul two_ne_zero hr.ne']
  exact add_le_add_left (by linarith only [Real.log_le_sub_one_of_pos zero_lt_two]) _


end RemovableSingularityLean.OneSidedCurvature
