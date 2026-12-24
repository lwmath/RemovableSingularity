/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrame
import RemovableSingularityLean.Weights.BandSignedEntry
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.OrderClosed

/-!
# Entry times and local order for fractional masses

§6. The bias denominator stays fixed as the
point moves. A bias with distinct entry times determines the same
preceding labels throughout a neighborhood of the base point.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real OrderedLine
open scoped Topology

variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3} {p n : E3 → E3}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {y : ℝ}

theorem band_fraction_time (hx : 0 < ‖x‖) (hf : bandFrame S M δ i x p n s a)
    (hy : y ∈ s) (hne : y ≠ 0) (u : Bias) :
    let R := fderiv ℝ (fun z => log ‖p z‖) x
    HasFDerivAt (fun z => log (entryTime 0 (a y z) u)) (bandHeightForm p a x y - R) x := by
  intro R
  obtain ⟨hpx, hp, _, _, _, _, _, _, _, ha, _, hc, _⟩ := hf
  have h0 := (ha y hy).trans_ne hne
  have hnorm : 0 < ‖p x‖ := by rwa [hpx]
  have hn := hp.norm ℝ (norm_pos_iff.mp hnorm)
  have hr := ((hn.log hnorm.ne').differentiableAt one_ne_zero).hasFDerivAt
  have hct := (hc y hy).1
  have hh : HasFDerivAt (fun z => log (|a y z| * ‖p z‖)) (bandHeightForm p a x y) x :=
    (((hct.abs h0).mul hn).log (mul_ne_zero (abs_ne_zero.mpr h0) hnorm.ne')).differentiableAt
      one_ne_zero |>.hasFDerivAt
  refine (band_signed_entry h0 hct.continuousAt (D := bandHeightForm p a x y - R) ?_ u).2
  refine (hh.sub hr).congr_of_eventuallyEq ?_
  filter_upwards [hn.continuousAt.eventually (lt_mem_nhds hnorm),
    hct.continuousAt.eventually_ne h0] with z hz hz'
  simp only [Pi.sub_apply, log_mul (abs_ne_zero.mpr hz') hz.ne', add_sub_cancel_right]

theorem band_fraction_order (hf : bandFrame S M δ i x p n s a) (hy : y ∈ s)
    {u : Bias} (hu : Set.InjOn (fun b => entryTime 0 b u) s) :
    ∀ᶠ z in 𝓝 x, (s.filter fun b => entryTime 0 (a b z) u < entryTime 0 (a y z) u) =
      preceding s 0 y u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ha, hz, hc, _⟩ := hf
  let r := fun b z => entryTime 0 (a b z) u
  have hcont (b) (hb : b ∈ s) : ContinuousAt (r b) x := by
    by_cases h : b = 0
    · subst b
      have hzero : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] r 0 :=
        hz.mono fun _ he => by simp only [r, he, entryTime_self]
      exact continuousAt_const.congr hzero
    have hne := (ha b hb).trans_ne h
    have hct := (hc b hb).1
    have hd := (((hct.abs hne).log (abs_ne_zero.mpr hne)).differentiableAt one_ne_zero).hasFDerivAt
    exact (band_signed_entry hne hct.continuousAt hd u).1
  have ho : ∀ᶠ z in 𝓝 x, ∀ b ∈ s, r b z < r y z ↔ entryTime 0 b u < entryTime 0 y u := by
    refine (Finset.eventually_all _).mpr fun b hb => ?_
    by_cases h : b = y
    · subst b
      exact Eventually.of_forall fun _ => iff_of_false (lt_irrefl _) (lt_irrefl _)
    have hne : entryTime 0 b u ≠ entryTime 0 y u := fun h' => h (hu hb hy h')
    rcases hne.lt_or_gt with hlt | hgt
    · exact ((hcont b hb).eventually_lt (hcont y hy)
        (by simpa only [r, ha b hb, ha y hy] using hlt)).mono fun _ hz => iff_of_true hz hlt
    exact ((hcont y hy).eventually_lt (hcont b hb)
      (by simpa only [r, ha b hb, ha y hy] using hgt)).mono fun _ hz => iff_of_false hz.not_gt hgt.not_gt
  exact ho.mono fun _ hz => Finset.filter_congr hz

end RemovableSingularityLean.Weights
