/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCoefficients
public import RemovableSingularityLean.Weights.BandScale
public import RemovableSingularityLean.OrderedLine.PerturbScaling
import RemovableSingularityLean.OrderedLine.PerturbAxes
import Mathlib.Tactic.Linarith

/-!
# Vanishing of the terminal coefficient

§6. Every atom in the central eighth enters strictly before
the cutoff for every bias. Its total mass already puts the argument below
the kernel support, even before counting any entries at the cutoff.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set MeasureTheory OrderedLine Finset

variable {k : ℝ → ℝ} {s : Finset ℝ} {a m : ℝ → ℝ} {L J θ : ℝ}

theorem band_terminal_strict (hs : Function.support k ⊆ Icc (-1) 1) (hJ : 0 < J)
    (hm : ∀ y ∈ s, 0 < m y)
    (h : exp (-L + 2 * J + θ * (1/20) * L) < ∑ y ∈ s with |a y| ≤ bandLength L / 8, m y)
    (u : Bias) {q : ℝ} (hq : 0 ≤ q) :
    let T := bandLength L
    let U := -log (((∑ y ∈ s with entryTime 0 (a y) u < T, m y) + q) * T ^ θ)
    U < L - J ∧ cumulative (scaledKernel k L J) U = 0 ∧ scaledKernel k L J U = 0 := by
  intro T U
  have ht : 0 < T := exp_pos _
  let M := (∑ y ∈ s with entryTime 0 (a y) u < T, m y) + q
  have hM : exp (-L + 2 * J + θ * (1/20) * L) < M := by
    refine h.trans_le (le_add_of_le_of_nonneg ?_ hq)
    refine sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ => (hm y (mem_filter.mp hy).1).le
    intro y hy
    obtain ⟨hy, ha⟩ := mem_filter.mp hy
    obtain ⟨hl, hr⟩ := abs_le.mp (show |a y| ≤ T / 8 from ha)
    refine mem_filter.mpr ⟨hy, (entryTime_lt_iff _ _ _ ht).mpr ⟨?_, ?_⟩⟩
    · linarith only [ht, hl, mul_le_mul_of_nonneg_right u.2.1 ht.le]
    · linarith only [ht, hr, mul_le_mul_of_nonneg_right u.2.2 ht.le]
  have hp := (exp_pos _).trans hM
  have hl : U < L - J := by
    change -log (M * T ^ θ) < L - J
    have he : log T = -(1/20) * L := log_exp _
    rw [log_mul hp.ne' (rpow_pos_of_pos ht θ).ne', log_rpow ht, he]
    linarith only [(lt_log_iff_exp_lt hp).mpr hM, hJ]
  have hz (v : ℝ) (hv : v ≤ U) : scaledKernel k L J v = 0 := by
    by_contra hn
    exact (hv.trans_lt hl).not_ge (scaledKernel_support hs hJ L hn).1
  exact ⟨hl, setIntegral_eq_zero_of_forall_eq_zero hz, hz U le_rfl⟩

theorem band_terminal_zero (hs : Function.support k ⊆ Icc (-1) 1) (hJ : 0 < J)
    (hm : ∀ y ∈ s, 0 < m y)
    (h : exp (-L + 2 * J + θ * (1/20) * L) < ∑ y ∈ s with |a y| ≤ bandLength L / 8, m y)
    (u : Bias) : bandTerminal (scaledKernel k L J) θ s a m (bandLength L) u = 0 := by
  let T := bandLength L
  let A := ∑ y ∈ s with entryTime 0 (a y) u < T, m y
  let B := ∑ y ∈ s with entryTime 0 (a y) u ≤ T, m y
  have hab : A ≤ B := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ => (hm y (mem_filter.mp hy).1).le
    intro y hy
    obtain ⟨hy, ht⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, ht.le⟩
  have hz := (band_terminal_strict hs hJ hm h u (sub_nonneg.mpr hab)).2.1
  change cumulative (scaledKernel k L J) (-log ((A + (B - A)) * T ^ θ)) = 0 at hz
  rw [add_comm A, sub_add_cancel] at hz
  exact hz

end RemovableSingularityLean.Weights
