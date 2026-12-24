/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Arclength along a full polar level

§5. The angular speed on a fixed positive radial
slice has a positive lower bound. Its primitive on the unwrapped
angle line can therefore be inverted for all signed lengths.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory

theorem flux_level_length {j : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hj : Continuous j) (hb : ∀ t, c ≤ j t) :
    ∃ a : ℝ ≃o ℝ, a 0 = 0 ∧ (∀ t, a t = ∫ u in (0 : ℝ)..t, j u) ∧
      (∀ t, HasDerivAt a (j t) t) ∧
      (∀ t, HasDerivAt a.symm (j (a.symm t))⁻¹ t) ∧
      ∀ x y, x ≤ y → c * (y - x) ≤ a y - a x := by
  let A := fun t => ∫ u in (0 : ℝ)..t, j u
  have hd (t) : HasDerivAt A (j t) t :=
    intervalIntegral.integral_hasDerivAt_right (hj.intervalIntegrable _ _)
      hj.aestronglyMeasurable.stronglyMeasurableAtFilter hj.continuousAt
  have h0 : A 0 = 0 := by simp [A]
  have hmono : StrictMono A := strictMono_of_deriv_pos fun x =>
    (hc.trans_le (hb x)).trans_eq (hd x).deriv.symm
  have hle (x y : ℝ) (h : x ≤ y) : c * (y - x) ≤ A y - A x := by
    have hu : A x + (∫ t in x..y, j t) = A y :=
      intervalIntegral.integral_add_adjacent_intervals
        (hj.intervalIntegrable _ _) (hj.intervalIntegrable _ _)
    rw [← hu,add_sub_cancel_left,mul_comm]
    have h' := intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (c := c) (μ := volume)) (hj.intervalIntegrable _ _) (fun t _ => hb t)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h'
  have hsurj : Function.Surjective A := by
    intro b
    have hcont : Continuous A := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    have he := mul_div_cancel₀ b hc.ne'
    have h₁ := min_le_right (b/c) 0
    have h₂ := le_max_right (b/c) 0
    have ha := mul_le_mul_of_nonneg_left (min_le_left (b/c) 0) hc.le
    have hb' := mul_le_mul_of_nonneg_left (le_max_left (b/c) 0) hc.le
    have H : b ∈ Icc (A (min (b/c) 0)) (A (max (b/c) 0)) := by
      constructor
      · linarith only [hle _ _ h₁,h0,he,ha]
      linarith only [hle _ _ h₂,h0,he,hb']
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (h₁.trans h₂) hcont.continuousOn H
    exact ⟨t,ht⟩
  let a := hmono.orderIsoOfSurjective A hsurj
  refine ⟨a,h0,fun _ => rfl,hd,?_,hle⟩
  intro t
  exact (hd (a.symm t)).of_local_left_inverse a.symm.continuous.continuousAt
    (hc.trans_le (hb _)).ne' (Eventually.of_forall a.apply_symm_apply)

end RemovableSingularityLean.IntrinsicFlux
