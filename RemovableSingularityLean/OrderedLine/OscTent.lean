/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.OscEnergy
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Deviation of a primitive from its chord

For the square function in `l:osc` we measure the maximal deviation of
the primitive on each interval from the chord between its endpoints.
A bisection only introduces one new vertex, whose deviation is exactly
a multiple of the difference of the two half-interval means.
-/

public section

open MeasureTheory Real
open scoped ENNReal InnerProductSpace

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : ℝ → E} {r : ℝ}

/-- Error in replacing the primitive by its chord, at distance `t`
from the left endpoint of an interval of length `r`. -/
@[expose] noncomputable def chordError (f : ℝ → E) (x r t : ℝ) : E :=
  (∫ η in x..x + t, f η) - t • avgPlus f x r

/-- The greatest deviation on the whole closed interval. -/
@[expose] noncomputable def chordHeight (f : ℝ → E) (x r : ℝ) : ℝ :=
  sSup ((fun t => ‖chordError f x r t‖) '' Set.Icc 0 r)

/-- Deviation divided by interval length. -/
@[expose] noncomputable def chordRatio (f : ℝ → E) (x r : ℝ) : ℝ :=
  chordHeight f x r / r

private theorem chordError_bound (hf : MemLp f 2 volume) (x : ℝ) (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 r) :
    ‖chordError f x r t‖ ≤ 2 * r * avgPlus (fun η => ‖f η‖) x r := by
  have hx := le_add_of_nonneg_right (a := x) hr.le
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
    (osc_intervalIntegrable hf x _).norm
  have ha : ‖∫ η in x..x + t, f η‖ ≤ r * avgPlus (fun η => ‖f η‖) x r := by
    refine (intervalIntegral.norm_integral_le_integral_norm
      (le_add_of_nonneg_right ht.1)).trans ?_
    rw [avgPlus, smul_eq_mul, mul_inv_cancel_left₀ hr.ne',
      intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le
        (le_add_of_nonneg_right ht.1)]
    exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun η => norm_nonneg _)
      (Filter.Eventually.of_forall fun η hη => ⟨hη.1, hη.2.trans (add_le_add_right ht.2 x)⟩)
  have hb : ‖t • avgPlus f x r‖ ≤ r * avgPlus (fun η => ‖f η‖) x r := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_mul ht.2 (norm_avgPlus_le_avgPlus_norm f x hr) (norm_nonneg _) hr.le
  exact (norm_sub_le _ _).trans (by linarith only [ha, hb])

theorem norm_chordError_le (hf : MemLp f 2 volume) (x : ℝ) (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 r) : ‖chordError f x r t‖ ≤ chordHeight f x r := by
  refine le_csSup ⟨2 * r * avgPlus (fun η => ‖f η‖) x r, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact chordError_bound hf x hr hu

theorem chordHeight_nonneg (hf : MemLp f 2 volume) (x : ℝ) (hr : 0 < r) :
    0 ≤ chordHeight f x r :=
  (norm_nonneg _).trans (norm_chordError_le hf x hr (Set.left_mem_Icc.mpr hr.le))

theorem chordRatio_nonneg (hf : MemLp f 2 volume) (x : ℝ) (hr : 0 < r) :
    0 ≤ chordRatio f x r := div_nonneg (chordHeight_nonneg hf x hr) hr.le

theorem measurable_chordRatio (hf : MemLp f 2 volume) (hr : 0 < r) :
    Measurable (fun x => chordRatio f x r) := by
  suffices hh : Measurable (fun x => chordHeight f x r) from hh.div_const _
  refine measurable_of_Ioi fun v => IsOpen.measurableSet
    (isOpen_iff_forall_mem_open.mpr fun x hx => ?_)
  change v < chordHeight f x r at hx
  have hex : ∃ t ∈ Set.Icc 0 r, v < ‖chordError f x r t‖ := by
    by_contra! h
    refine hx.not_ge (csSup_le ((Set.nonempty_Icc.mpr hr.le).image _) ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  obtain ⟨t, ht, h⟩ := hex
  have hi := osc_intervalIntegrable hf
  have hc := intervalIntegral.continuous_primitive hi 0
  have hp : Continuous (fun x => ∫ η in x..x + t, f η) := by
    refine ((hc.comp (continuous_id.add (continuous_const (y := t)))).sub hc).congr fun z => ?_
    exact sub_eq_iff_eq_add'.mpr
      (intervalIntegral.integral_add_adjacent_intervals (hi 0 z) (hi z (z + t))).symm
  have he : Continuous (fun z => chordError f z r t) :=
    hp.sub (continuous_const.smul (continuous_avgPlus_base hf r))
  exact ⟨{z | v < ‖chordError f z r t‖}, fun z hz =>
    (show v < ‖chordError f z r t‖ from hz).trans_le (norm_chordError_le hf z hr ht),
    isOpen_lt continuous_const he.norm, h⟩

theorem chord_sq_energy (hf : MemLp f 2 volume) (hr : 0 < r) :
    Integrable (fun x => chordRatio f x r ^ 2) ∧
      (∫ x, chordRatio f x r ^ 2) ≤ 4 * ∫ x, ‖f x‖ ^ 2 := by
  obtain ⟨ha, he⟩ := avgPlus_sq_energy hf.norm hr
  have h (x : ℝ) : chordRatio f x r ^ 2 ≤ 4 * ‖avgPlus (fun η => ‖f η‖) x r‖ ^ 2 := by
    have hh : chordHeight f x r ≤ 2 * r * avgPlus (fun η => ‖f η‖) x r := by
      refine csSup_le ((Set.nonempty_Icc.mpr hr.le).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact chordError_bound hf x hr ht
    have hr' : chordRatio f x r ≤ 2 * avgPlus (fun η => ‖f η‖) x r := by
      rw [chordRatio, div_le_iff₀ hr]
      exact hh.trans_eq (by ring)
    rw [Real.norm_eq_abs, sq_abs]
    exact (pow_le_pow_left₀ (chordRatio_nonneg hf x hr) hr' 2).trans_eq (by ring)
  have hi : Integrable (fun x => chordRatio f x r ^ 2) := by
    refine (ha.const_mul 4).mono'
      ((measurable_chordRatio hf hr).pow_const 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h x
  refine ⟨hi, (integral_mono hi (ha.const_mul 4) h).trans ?_⟩
  rw [integral_const_mul]
  simp only [norm_norm] at he
  exact mul_le_mul_of_nonneg_left he (by norm_num)

private theorem chordHeight_double (hf : MemLp f 2 volume) (x : ℝ) (hr : 0 < r) :
    chordHeight f x (2 * r) ≤ max (chordHeight f x r) (chordHeight f (x + r) r) +
      (r / 2) * ‖avgPlus f x r - avgPlus f (x + r) r‖ := by
  have havg : avgPlus f x (2 * r) =
      (1 / 2 : ℝ) • (avgPlus f x r + avgPlus f (x + r) r) := by
    rw [← avgPlus_double hf x hr, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_smul]
  refine csSup_le ((Set.nonempty_Icc.mpr (by positivity : 0 ≤ 2 * r)).image _) ?_
  rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
  dsimp only
  rcases le_total t r with h | h
  · have he : chordError f x (2 * r) t = chordError f x r t +
        (t / 2) • (avgPlus f x r - avgPlus f (x + r) r) := by
      unfold chordError
      rw [havg]
      module
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_chordError_le hf x hr ⟨ht, h⟩).trans (le_max_left _ _)) ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t / 2)]
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) (norm_nonneg _)
  · have ha : (∫ η in x..x + r, f η) = r • avgPlus f x r := by
      rw [avgPlus, smul_inv_smul₀ hr.ne']
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (osc_intervalIntegrable hf x (x + r)) (osc_intervalIntegrable hf _ (x + t))
    have he : chordError f x (2 * r) t = chordError f (x + r) r (t - r) +
        ((2 * r - t) / 2) • (avgPlus f x r - avgPlus f (x + r) r) := by
      unfold chordError
      rw [havg, show x + r + (t - r) = x + t by ring, ← hi, ha]
      module
    rw [he]
    have hm : t - r ∈ Set.Icc 0 r := ⟨sub_nonneg.mpr h, by linarith only [ht']⟩
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_chordError_le hf (x + r) hr hm).trans (le_max_right _ _)) ?_)
    rw [norm_smul, Real.norm_of_nonneg (by linarith only [ht'] : 0 ≤ (2 * r - t) / 2)]
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) (norm_nonneg _)

private theorem sq_max_estimate (a b d : ℝ) :
    (max a b / 2 + d / 4) ^ 2 ≤ 3 / 8 * (a ^ 2 + b ^ 2) + 3 / 16 * d ^ 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    linarith only [sq_nonneg a, sq_nonneg (b - d)]
  · rw [max_eq_left h]
    linarith only [sq_nonneg b, sq_nonneg (a - d)]

private theorem chordRatio_double_sq (hf : MemLp f 2 volume) (x : ℝ) (hr : 0 < r) :
    chordRatio f x (2 * r) ^ 2 ≤
      3 / 8 * (chordRatio f x r ^ 2 + chordRatio f (x + r) r ^ 2) +
      3 / 16 * ‖avgPlus f x r - avgPlus f (x + r) r‖ ^ 2 := by
  refine le_trans (pow_le_pow_left₀ (chordRatio_nonneg hf x (by positivity)) ?_ 2)
    (sq_max_estimate _ _ _)
  unfold chordRatio
  rw [max_div_div_right hr.le, div_le_iff₀ (by positivity : 0 < 2 * r)]
  exact (chordHeight_double hf x hr).trans_eq (by field_simp; ring)

/-- Three times the sum of the energies of the mean and of the
normalized chord deviation. Its decrease pays for the next deviation. -/
@[expose] noncomputable def chordPotential (f : ℝ → E) (r : ℝ) : ℝ :=
  3 * ((∫ x, chordRatio f x r ^ 2) + ∫ x, ‖avgPlus f x r‖ ^ 2)

theorem chordPotential_nonneg (f : ℝ → E) (r : ℝ) : 0 ≤ chordPotential f r :=
  mul_nonneg (by norm_num) (add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (integral_nonneg (fun _ => sq_nonneg _)))

theorem chordPotential_le (hf : MemLp f 2 volume) (hr : 0 < r) :
    chordPotential f r ≤ 15 * ∫ x, ‖f x‖ ^ 2 := by
  unfold chordPotential
  linarith only [(chord_sq_energy hf hr).2, (avgPlus_sq_energy hf hr).2]

theorem chordPotential_drop (hf : MemLp f 2 volume) (hr : 0 < r) :
    (∫ x, chordRatio f x (2 * r) ^ 2) ≤ chordPotential f r - chordPotential f (2 * r) := by
  have ha := (chord_sq_energy hf hr).1
  have hb : Integrable (fun x => chordRatio f (x + r) r ^ 2) :=
    (measurePreserving_add_right volume r).integrable_comp_of_integrable ha
  have hs : Integrable (fun x => chordRatio f x r ^ 2 + chordRatio f (x + r) r ^ 2) := ha.add hb
  obtain ⟨hd, he⟩ := avgPlus_energy_drop hf hr
  have hc := (chord_sq_energy hf (show 0 < 2 * r by positivity)).1
  have h : (∫ x, chordRatio f x (2 * r) ^ 2) ≤
      ∫ x, 3 / 8 * (chordRatio f x r ^ 2 + chordRatio f (x + r) r ^ 2) +
        3 / 16 * ‖avgPlus f x r - avgPlus f (x + r) r‖ ^ 2 :=
    integral_mono hc ((hs.const_mul _).add (hd.const_mul _)) (fun x => chordRatio_double_sq hf x hr)
  rw [integral_add (hs.const_mul _) (hd.const_mul _), integral_const_mul, integral_const_mul,
    integral_add ha hb, integral_add_right_eq_self (fun x => chordRatio f x r ^ 2), he] at h
  unfold chordPotential
  linarith only [h]

end RemovableSingularityLean.OrderedLine
