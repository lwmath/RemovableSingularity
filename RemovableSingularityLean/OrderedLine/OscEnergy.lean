/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.DyadicOscillation
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy of adjacent interval averages

For `l:osc` (Appendix) we use orthogonality under
interval subdivision in the original variable. The parallelogram law
and translation invariance give an exact energy drop at each doubling.
This proof works for arbitrary real Hilbert spaces.
-/

public section

open MeasureTheory Real
open scoped ENNReal InnerProductSpace

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {r : ℝ}

theorem osc_intervalIntegrable (hf : MemLp f 2 volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- The average of a scalar integrable function preserves its integral
over the mass axis. -/
theorem integral_avgPlus {p : ℝ → ℝ} (hp : Integrable p) (hr : 0 < r) :
    Integrable (fun x => avgPlus p x r) ∧ (∫ x, avgPlus p x r) = ∫ x, p x := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 r)
  have he (x : ℝ) : avgPlus p x r = r⁻¹ * ∫ t, p (t + x) ∂μ := by
    unfold μ
    rw [← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_comp_add_right,
      zero_add, add_comm r x, avgPlus, smul_eq_mul]
  let F := fun t x => p (t + x)
  have hi : Integrable (Function.uncurry F) (μ.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume) :=
      hp.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_add μ volume)
    refine (integrable_prod_iff hm).mpr ⟨Filter.Eventually.of_forall (fun t =>
      (measurePreserving_add_left volume t).integrable_comp_of_integrable hp), ?_⟩
    change Integrable (fun t => ∫ x : ℝ, ‖p (t + x)‖) μ
    simp_rw [integral_add_left_eq_self (fun x => ‖p x‖)]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  simp_rw [he]
  refine ⟨hi.integral_prod_right.const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_integral_swap hi]
  unfold F μ
  simp_rw [integral_add_left_eq_self p]
  rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left hr.le, smul_eq_mul,
    inv_mul_cancel_left₀ hr.ne']

variable [InnerProductSpace ℝ E] [CompleteSpace E]

theorem continuous_avgPlus_base (hf : MemLp f 2 volume) (r : ℝ) :
    Continuous (fun x => avgPlus f x r) := by
  have h := osc_intervalIntegrable hf
  have hc := intervalIntegral.continuous_primitive h 0
  have hp : Continuous (fun x => ∫ t in x..x + r, f t) := by
    refine ((hc.comp (continuous_id.add (continuous_const (y := r)))).sub hc).congr fun x => ?_
    exact sub_eq_iff_eq_add'.mpr
      (intervalIntegral.integral_add_adjacent_intervals (h 0 x) (h x (x + r))).symm
  exact continuous_const.smul hp

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem avgPlus_norm_sq_aux (hf : MemLp f 2 volume) (x : ℝ) (hr : 0 < r) :
    (avgPlus (fun t => ‖f t‖) x r) ^ 2 ≤ avgPlus (fun t => ‖f t‖ ^ 2) x r := by
  let A := avgPlus (fun t => ‖f t‖) x r
  let S := Set.Ioc x (x + r)
  have hx := le_add_of_nonneg_right (a := x) hr.le
  have hi : IntegrableOn (fun t => ‖f t‖) S :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (osc_intervalIntegrable hf x _).norm
  have hi' : IntegrableOn (fun t => ‖f t‖ ^ 2) S :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).integrableOn
  have hc : IntegrableOn (fun _ => A ^ 2) S :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have h : (∫ t in S, 2 * A * ‖f t‖) ≤ ∫ t in S, ‖f t‖ ^ 2 + A ^ 2 :=
    integral_mono (Integrable.const_mul hi _) (hi'.add hc) fun t => by
      dsimp only
      linarith only [sq_nonneg (‖f t‖ - A)]
  have he : (∫ t in S, ‖f t‖) = r * A := by
    unfold A S
    rw [avgPlus, intervalIntegral.integral_of_le hx, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
  rw [integral_const_mul, he, integral_add hi' hc, setIntegral_const,
    show volume.real S = r by rw [Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left hr.le],
    smul_eq_mul] at h
  change A ^ 2 ≤ _
  rw [avgPlus, intervalIntegral.integral_of_le hx, smul_eq_mul, le_inv_mul_iff₀ hr]
  unfold S at h
  linarith only [h]

theorem norm_avgPlus_le_avgPlus_norm (f : ℝ → E) (x : ℝ) (hr : 0 < r) :
    ‖avgPlus f x r‖ ≤ avgPlus (fun t => ‖f t‖) x r := by
  rw [avgPlus, avgPlus, norm_smul, smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm (le_add_of_nonneg_right hr.le))
    (inv_nonneg.mpr hr.le)

theorem avgPlus_sq_energy (hf : MemLp f 2 volume) (hr : 0 < r) :
    Integrable (fun x => ‖avgPlus f x r‖ ^ 2) ∧
      (∫ x, ‖avgPlus f x r‖ ^ 2) ≤ ∫ x, ‖f x‖ ^ 2 := by
  have hs := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  obtain ⟨hi, he⟩ := integral_avgPlus hs hr
  have h (x : ℝ) : ‖avgPlus f x r‖ ^ 2 ≤ avgPlus (fun t => ‖f t‖ ^ 2) x r :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_avgPlus_le_avgPlus_norm f x hr) 2).trans
      (avgPlus_norm_sq_aux hf x hr)
  have ha : Integrable (fun x => ‖avgPlus f x r‖ ^ 2) := by
    refine hi.mono' ((continuous_avgPlus_base hf r).norm.pow 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h x
  exact ⟨ha, (integral_mono ha hi h).trans_eq he⟩

theorem avgPlus_double (hf : MemLp f 2 volume) (x : ℝ) (hr : 0 < r) :
    (2 : ℝ) • avgPlus f x (2 * r) = avgPlus f x r + avgPlus f (x + r) r := by
  rw [avgPlus, avgPlus, avgPlus, ← smul_add,
    intervalIntegral.integral_add_adjacent_intervals (osc_intervalIntegrable hf _ _)
      (osc_intervalIntegrable hf _ _), smul_smul,
    show (2 : ℝ) * (2 * r)⁻¹ = r⁻¹ by field_simp,
    show x + r + r = x + 2 * r by ring]

/-- Energy lost by doubling the scale equals one quarter of the
integrated squared difference between the two adjacent means. -/
theorem avgPlus_energy_drop (hf : MemLp f 2 volume) (hr : 0 < r) :
    Integrable (fun x => ‖avgPlus f x r - avgPlus f (x + r) r‖ ^ 2) ∧
    (∫ x, ‖avgPlus f x r - avgPlus f (x + r) r‖ ^ 2) =
      4 * ((∫ x, ‖avgPlus f x r‖ ^ 2) - ∫ x, ‖avgPlus f x (2 * r)‖ ^ 2) := by
  have ha := (avgPlus_sq_energy hf hr).1
  have hb : Integrable (fun x => ‖avgPlus f (x + r) r‖ ^ 2) :=
    (measurePreserving_add_right volume r).integrable_comp_of_integrable ha
  have hc := (avgPlus_sq_energy hf (show 0 < 2 * r by positivity)).1
  have he (x : ℝ) :
      ‖avgPlus f x r - avgPlus f (x + r) r‖ ^ 2 =
        2 * (‖avgPlus f x r‖ ^ 2 + ‖avgPlus f (x + r) r‖ ^ 2) -
          4 * ‖avgPlus f x (2 * r)‖ ^ 2 := by
    have h := parallelogram_law_with_norm ℝ (avgPlus f x r) (avgPlus f (x + r) r)
    rw [← avgPlus_double hf x hr, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith only [h]
  simp_rw [he]
  have hs : Integrable (fun x => ‖avgPlus f x r‖ ^ 2 + ‖avgPlus f (x + r) r‖ ^ 2) := ha.add hb
  refine ⟨(hs.const_mul 2).sub (hc.const_mul 4), ?_⟩
  rw [integral_sub (hs.const_mul 2) (hc.const_mul 4), integral_const_mul,
    integral_const_mul, integral_add ha hb,
    integral_add_right_eq_self (fun x => ‖avgPlus f x r‖ ^ 2)]
  ring

end RemovableSingularityLean.OrderedLine
