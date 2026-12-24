/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.OscTent
public import RemovableSingularityLean.OrderedLine.EndpointSquareFunction
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The two-sided oscillation square function

We prove `l:osc` (Appendix) by dyadic subdivision.
Every interval used for a fixed center and scale is contained in the
same interval of length four times the shortest admissible length.
Comparison with the common chord and telescoping the energy drop
therefore control the diameter, simultaneously for both directions
and for the whole continuum of lengths. This real-variable proof
replaces the frequency decomposition in the manuscript.
-/

public section

open MeasureTheory Real
open scoped ENNReal InnerProductSpace

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : ℝ → E} {r : ℝ}

open Finset

private theorem subinterval_chord_bound (hf : MemLp f 2 volume) (x : ℝ) (hr : 0 < r)
    {t u s : ℝ} (ht : t ∈ Set.Icc 0 (4 * r)) (hu : u ∈ Set.Icc 0 (4 * r))
    (hs : r ≤ s) (he : u - t = s) :
    ‖s⁻¹ • (∫ η in x + t..x + u, f η) - avgPlus f x (4 * r)‖ ≤
      8 * chordRatio f x (4 * r) := by
  have hp := hr.trans_le hs
  have hr' : 0 < 4 * r := by positivity
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (osc_intervalIntegrable hf x (x + t)) (osc_intervalIntegrable hf _ (x + u))
  have hid : s • (s⁻¹ • (∫ η in x + t..x + u, f η) - avgPlus f x (4 * r)) =
      chordError f x (4 * r) u - chordError f x (4 * r) t := by
    rw [smul_sub, smul_inv_smul₀ hp.ne', chordError, chordError, ← hi, ← he]
    module
  apply le_of_mul_le_mul_left _ hp
  nth_rw 1 [← Real.norm_of_nonneg hp.le]
  rw [← norm_smul, hid]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_chordError_le hf x hr' hu)
    (norm_chordError_le hf x hr' ht)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs
    (mul_nonneg (by norm_num) (chordRatio_nonneg hf x hr')))
  exact le_of_eq (by unfold chordRatio; field_simp; ring)

private theorem dyadicValues_chord (hf : MemLp f 2 volume) (ξ : ℝ) (j : ℤ)
    {A : E} (hA : A ∈ dyadicValues f ξ j) :
    let r := (2 : ℝ) ^ j
    ‖A - avgPlus f (ξ - 2 * r) (4 * r)‖ ≤ 8 * chordRatio f (ξ - 2 * r) (4 * r) := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  have hmid : 2 * r ∈ Set.Icc 0 (4 * r) := ⟨by positivity, by linarith only [hr]⟩
  have hup (s : ℝ) (hs : s ∈ dyadic j) : s ≤ 2 * r := by
    unfold r
    rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hs.2
  rcases hA with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · have hu : 2 * r + s ∈ Set.Icc 0 (4 * r) :=
      ⟨add_nonneg hmid.1 (dyadic_pos hs).le, by linarith only [hup s hs]⟩
    have h := subinterval_chord_bound hf (ξ - 2 * r) hr hmid hu hs.1 (by ring)
    rw [sub_add_cancel, show ξ - 2 * r + (2 * r + s) = ξ + s by ring] at h
    exact h
  · have ht : 2 * r - s ∈ Set.Icc 0 (4 * r) :=
      ⟨sub_nonneg.mpr (hup s hs), (sub_le_self _ (dyadic_pos hs).le).trans hmid.2⟩
    have h := subinterval_chord_bound hf (ξ - 2 * r) hr ht hmid hs.1 (by ring)
    rw [sub_add_cancel, show ξ - 2 * r + (2 * r - s) = ξ - s by ring] at h
    exact h

theorem dyadicOsc_le_chordRatio (hf : MemLp f 2 volume) (ξ : ℝ) (j : ℤ) :
    let r := (2 : ℝ) ^ j
    dyadicOsc f ξ j ≤ 16 * chordRatio f (ξ - 2 * r) (4 * r) := by
  intro r
  let P := avgPlus f (ξ - 2 * r) (4 * r)
  have hr : 0 < r := by unfold r; positivity
  refine Metric.diam_le_of_forall_dist_le
    (mul_nonneg (by norm_num) (chordRatio_nonneg hf _ (by positivity))) fun A hA B hB => ?_
  rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub A P B).trans ?_
  rw [norm_sub_rev P B, show (16 : ℝ) = 8 + 8 by norm_num, add_mul]
  exact add_le_add (dyadicValues_chord hf ξ j hA) (dyadicValues_chord hf ξ j hB)

/-- The integral of each squared oscillation is bounded by the decrease
of the chord potential at the two succeeding scales. -/
theorem dyadicOsc_sq_drop (hf : MemLp f 2 volume) (j : ℤ) :
    Integrable (fun ξ => dyadicOsc f ξ j ^ 2) ∧
      (∫ ξ, dyadicOsc f ξ j ^ 2) ≤ 256 * (chordPotential f (2 * 2 ^ j) -
        chordPotential f (2 * 2 ^ (j + 1))) := by
  let r := (2 : ℝ) ^ j
  have hr : 0 < r := by unfold r; positivity
  have hc := (chord_sq_energy hf (show 0 < 4 * r by positivity)).1
  have ht : Integrable (fun ξ => chordRatio f (ξ + -(2 * r)) (4 * r) ^ 2) :=
    (measurePreserving_add_right volume (-(2 * r))).integrable_comp_of_integrable hc
  have h (ξ : ℝ) : dyadicOsc f ξ j ^ 2 ≤ 256 * chordRatio f (ξ + -(2 * r)) (4 * r) ^ 2 := by
    have hn : 0 ≤ dyadicOsc f ξ j := Metric.diam_nonneg
    refine (pow_le_pow_left₀ hn (dyadicOsc_le_chordRatio hf ξ j) 2).trans_eq ?_
    rw [mul_pow, sub_eq_add_neg, show (16 : ℝ) ^ 2 = 256 by norm_num]
  have hi : Integrable (fun ξ => dyadicOsc f ξ j ^ 2) := by
    refine (ht.const_mul 256).mono'
      ((measurable_dyadicOsc (osc_intervalIntegrable hf) j).pow_const 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h ξ
  refine ⟨hi, (integral_mono hi (ht.const_mul 256) h).trans ?_⟩
  rw [integral_const_mul, integral_add_right_eq_self (fun x => chordRatio f x (4 * r) ^ 2),
    zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm ((2 : ℝ) ^ j) 2,
    show (4 : ℝ) * r = 2 * (2 * r) by ring]
  exact mul_le_mul_of_nonneg_left (chordPotential_drop hf (show 0 < 2 * r by positivity))
    (by norm_num)

private theorem dyadicOsc_sq_segment (hf : MemLp f 2 volume) (a : ℤ) (n : ℕ) :
    (∑ j ∈ Icc a (a + n), ∫ ξ, dyadicOsc f ξ j ^ 2) ≤ 256 * chordPotential f (2 * 2 ^ a) := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Icc_self, sum_singleton]
    exact (dyadicOsc_sq_drop hf a).2.trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (chordPotential_nonneg _ _)) (by norm_num))
  | succ n ih =>
    have he : Icc a (a + (↑(n + 1) : ℤ)) = insert a (Icc (a + 1) (a + 1 + n)) := by
      ext k
      simp only [mem_insert, mem_Icc]
      omega
    rw [he, sum_insert (by simp only [mem_Icc]; omega)]
    linarith only [(dyadicOsc_sq_drop hf a).2, ih (a + 1)]

theorem sum_integral_sq_dyadicOsc_le (hf : MemLp f 2 volume) (I : Finset ℤ) :
    (∑ j ∈ I, ∫ ξ, dyadicOsc f ξ j ^ 2) ≤ 3840 * ∫ x, ‖f x‖ ^ 2 := by
  rcases I.eq_empty_or_nonempty with hI | hI
  · rw [hI, sum_empty]
    exact mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _))
  let a := I.min' hI
  let n := (I.max' hI - a).toNat
  have hs : I ⊆ Icc a (a + n) := by
    intro j hj
    refine mem_Icc.mpr ⟨I.min'_le j hj, (I.le_max' j hj).trans ?_⟩
    unfold n
    omega
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    integral_nonneg (fun _ => sq_nonneg _))).trans ((dyadicOsc_sq_segment hf a n).trans ?_)
  linarith only [chordPotential_le hf (show 0 < 2 * (2 : ℝ) ^ a by positivity)]

private theorem eLpNorm_sq_integral {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    (hg : AEStronglyMeasurable g volume) (hi : Integrable (fun x => ‖g x‖ ^ 2)) :
    eLpNorm g 2 volume ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.rpow_natCast, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg]
  have he : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [he, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ))]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [ENNReal.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

theorem tsum_sq_dyadicOsc_le (hf : MemLp f 2 volume) :
    (∑' j : ℤ, eLpNorm (fun ξ => dyadicOsc f ξ j) 2 volume ^ 2) ≤
      ENNReal.ofReal (3840 * ∫ x, ‖f x‖ ^ 2) := by
  have he (j : ℤ) : eLpNorm (fun ξ => dyadicOsc f ξ j) 2 volume ^ 2 =
      ENNReal.ofReal (∫ ξ, dyadicOsc f ξ j ^ 2) := by
    have hi := (dyadicOsc_sq_drop hf j).1
    have hm := (measurable_dyadicOsc (osc_intervalIntegrable hf) j).aestronglyMeasurable
      (μ := volume)
    rw [eLpNorm_sq_integral hm (by simpa only [Real.norm_eq_abs, sq_abs] using hi)]
    simp only [Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun I => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (sum_integral_sq_dyadicOsc_le hf I)

/-- The square-function estimate `l:osc` with an absolute constant, for
all scalar or real Hilbert-valued square-integrable functions. -/
theorem dyadicOsc_square_function (hf : MemLp f 2 volume) :
    (∑' j : ℤ, eLpNorm (fun ξ => dyadicOsc f ξ j) 2 volume ^ 2) ≤
      3840 * eLpNorm f 2 volume ^ 2 := by
  rw [eLpNorm_sq_integral hf.aestronglyMeasurable
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)]
  have h := tsum_sq_dyadicOsc_le hf
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3840), ENNReal.ofReal_ofNat] at h
  exact h

end RemovableSingularityLean.OrderedLine
