/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# First crossings and atomic averages on an ordered line

Appendix. For the closed moving interval the crossing
condition is a finite union of closed conditions, one for each possible
subset of admitted atoms. This accounts for jumps, including ties.

We prove the finite-cutoff update by Fubini, then sum the continuous
decrease and the jumps between successive atom entries. The result is
the mass identity for the actual interior and edge averages. The weighted
operator estimates of the following theorem are separate obligations.
-/

public section

open Finset Real MeasureTheory

namespace RemovableSingularityLean.OrderedLine

/-- The parameter interval for the asymmetric averages in the appendix. -/
noncomputable abbrev Bias := Set.Icc (1 / 4 : ℝ) (3 / 4)

/-- The mass of the closed interval in the appendix. -/
@[expose] noncomputable def intervalMass (s : Finset ℝ) (m : ℝ → ℝ) (x u t : ℝ) : ℝ :=
  ∑ y ∈ s with x - u * t ≤ y ∧ y ≤ x + (1 - u) * t, m y

variable {s : Finset ℝ} {m : ℝ → ℝ} {x θ t : ℝ}

theorem bias_pos (u : Bias) : 0 < (u : ℝ) := by
  linarith only [u.property.1]

theorem bias_lt_one (u : Bias) : (u : ℝ) < 1 := by
  linarith only [u.property.2]

theorem mass_le_intervalMass (hm : ∀ y ∈ s, 0 < m y) (hx : x ∈ s)
    (u : Bias) (ht : 0 ≤ t) : m x ≤ intervalMass s m x u t := by
  refine single_le_sum (fun y hy => (hm y (mem_filter.mp hy).1).le) ?_
  exact mem_filter.mpr ⟨hx, sub_le_self _ (mul_nonneg (bias_pos u).le ht),
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (bias_lt_one u).le) ht)⟩

theorem intervalMass_le_total (hm : ∀ y ∈ s, 0 < m y) (x u t : ℝ) :
    intervalMass s m x u t ≤ ∑ y ∈ s, m y :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => (hm i hi).le

theorem monotone_intervalMass (hm : ∀ y ∈ s, 0 < m y) (x : ℝ) (u : Bias) :
    Monotone (intervalMass s m x u) := by
  intro t t' htt'
  refine sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => (hm i (mem_filter.mp hi).1).le
  intro y hy
  obtain ⟨hys, hl, hr⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hys,
    (sub_le_sub_left (mul_le_mul_of_nonneg_left htt' (bias_pos u).le) _).trans hl,
    hr.trans (add_le_add_right (mul_le_mul_of_nonneg_left htt'
      (sub_nonneg.mpr (bias_lt_one u).le)) _)⟩

private theorem isClosed_crossing {α : Type*} [TopologicalSpace α]
    (hm : ∀ y ∈ s, 0 < m y) (x : ℝ) (hθ : 0 < θ) {u v t : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) (ht : Continuous t) :
    IsClosed {a | 0 < t a ∧ exp (-v a) ≤ intervalMass s m x (u a) (t a) * t a ^ θ} := by
  let S (a : α) := s.filter (fun y => x - u a * t a ≤ y ∧ y ≤ x + (1 - u a) * t a)
  have heq : {a | 0 < t a ∧ exp (-v a) ≤ intervalMass s m x (u a) (t a) * t a ^ θ} =
      ⋃ r ∈ s.powerset, ({a | 0 ≤ t a} ∩
        {a | exp (-v a) ≤ (∑ y ∈ r, m y) * t a ^ θ} ∩
        ⋂ y ∈ r, {a | x - u a * t a ≤ y ∧ y ≤ x + (1 - u a) * t a}) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, mem_powerset]
    constructor
    · rintro ⟨ha, he⟩
      exact ⟨S a, filter_subset _ _, ⟨ha.le, he⟩, fun y hy => (mem_filter.mp hy).2⟩
    · rintro ⟨r, hr, ⟨ha, he⟩, h⟩
      have hsub : r ⊆ S a := fun y hy => mem_filter.mpr ⟨hr hy, h y hy⟩
      have hsum : ∑ y ∈ r, m y ≤ intervalMass s m x (u a) (t a) :=
        sum_le_sum_of_subset_of_nonneg hsub fun y hy _ => (hm y (mem_filter.mp hy).1).le
      refine ⟨ha.lt_of_ne ?_, he.trans (mul_le_mul_of_nonneg_right hsum (rpow_nonneg ha _))⟩
      intro hz
      rw [← hz, zero_rpow hθ.ne', mul_zero] at he
      exact (exp_pos _).not_ge he
  rw [heq]
  refine isClosed_biUnion_finset fun r _ =>
    ((isClosed_le continuous_const ht).inter
      (isClosed_le hv.neg.rexp (continuous_const.mul
        (ht.rpow_const (fun _ => Or.inr hθ.le))))).inter ?_
  refine isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  exact (isClosed_le (continuous_const.sub (hu.mul ht)) continuous_const).inter
    (isClosed_le continuous_const (continuous_const.add ((continuous_const.sub hu).mul ht)))

/-- The infimum in the appendix. Only positive masses, a center in the
support and a positive exponent are required here. -/
@[expose] noncomputable def firstCrossing (_hm : ∀ y ∈ s, 0 < m y) (_hx : x ∈ s)
    (_hθ : 0 < θ) (u : Bias) (v : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ exp (-v) ≤ intervalMass s m x u t * t ^ θ}

variable (hm : ∀ y ∈ s, 0 < m y) (hx : x ∈ s) (hθ : 0 < θ)

theorem firstCrossing_isLeast (u : Bias) (v : ℝ) :
    IsLeast {t : ℝ | 0 < t ∧ exp (-v) ≤ intervalMass s m x u t * t ^ θ}
      (firstCrossing hm hx hθ u v) := by
  refine (isClosed_crossing hm x hθ (u := fun _ : ℝ => (u : ℝ))
    (v := fun _ => v) continuous_const continuous_const continuous_id).isLeast_csInf
    ?_ ⟨0, fun t ht => ht.1.le⟩
  have hp := div_pos (exp_pos (-v)) (hm x hx)
  let t := (exp (-v) / m x) ^ θ⁻¹
  have ht : 0 < t := rpow_pos_of_pos hp _
  refine ⟨t, ht, ?_⟩
  calc
    exp (-v) = m x * t ^ θ := by
      dsimp only [t]
      rw [rpow_inv_rpow hp.le hθ.ne', mul_div_cancel₀ _ (hm x hx).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (mass_le_intervalMass hm hx u ht.le)
      (rpow_nonneg ht.le _)

theorem firstCrossing_eq_iff (u : Bias) (v r : ℝ) :
    firstCrossing hm hx hθ u v = r ↔
      IsLeast {t : ℝ | 0 < t ∧ exp (-v) ≤ intervalMass s m x u t * t ^ θ} r :=
  ⟨fun h => h ▸ firstCrossing_isLeast hm hx hθ u v,
    fun hr => (firstCrossing_isLeast hm hx hθ u v).unique hr⟩

theorem firstCrossing_pos (u : Bias) (v : ℝ) : 0 < firstCrossing hm hx hθ u v :=
  (firstCrossing_isLeast hm hx hθ u v).1.1

theorem firstCrossing_le_iff (u : Bias) (v t : ℝ) :
    firstCrossing hm hx hθ u v ≤ t ↔
      0 < t ∧ exp (-v) ≤ intervalMass s m x u t * t ^ θ := by
  have h := firstCrossing_isLeast hm hx hθ u v
  refine ⟨fun ht => ⟨h.1.1.trans_le ht, h.1.2.trans ?_⟩, fun ht => h.2 ht⟩
  exact mul_le_mul (monotone_intervalMass hm x u ht)
    (rpow_le_rpow h.1.1.le ht hθ.le) (rpow_nonneg h.1.1.le _)
    ((hm x hx).le.trans (mass_le_intervalMass hm hx u (h.1.1.le.trans ht)))

theorem firstCrossing_le_iff_neg_log_le (u : Bias) (v : ℝ) (ht : 0 < t) :
    firstCrossing hm hx hθ u v ≤ t ↔ -log (intervalMass s m x u t * t ^ θ) ≤ v := by
  have hp := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht.le)
  rw [firstCrossing_le_iff, and_iff_right ht, neg_le, le_log_iff_exp_le
    (mul_pos hp (rpow_pos_of_pos ht _))]

theorem measurable_firstCrossing :
    Measurable (fun p : Bias × ℝ => firstCrossing hm hx hθ p.1 p.2) := by
  refine measurable_of_Iic fun t => ?_
  simp only [Set.preimage, Set.mem_Iic, firstCrossing_le_iff]
  exact (isClosed_crossing hm x hθ (continuous_subtype_val.comp continuous_fst)
    continuous_snd continuous_const).measurableSet

/-- Lower and upper scales from the total mass and the central atom. -/
theorem firstCrossing_bounds (u : Bias) (v : ℝ) {M : ℝ} (hM : ∑ y ∈ s, m y ≤ M) :
    (exp (-v) / M) ^ θ⁻¹ ≤ firstCrossing hm hx hθ u v ∧
    firstCrossing hm hx hθ u v ≤ (exp (-v) / m x) ^ θ⁻¹ := by
  have h := firstCrossing_isLeast hm hx hθ u v
  have hM' := (hm x hx).trans_le ((single_le_sum (fun y hy => (hm y hy).le) hx).trans hM)
  constructor
  · rw [rpow_inv_le_iff_of_pos (div_pos (exp_pos _) hM').le h.1.1.le hθ, div_le_iff₀' hM']
    exact h.1.2.trans (mul_le_mul_of_nonneg_right ((intervalMass_le_total hm _ _ _).trans hM)
      (rpow_nonneg h.1.1.le _))
  · have hp := div_pos (exp_pos (-v)) (hm x hx)
    have ht := rpow_pos_of_pos hp θ⁻¹
    refine h.2 ⟨ht, ?_⟩
    rw [rpow_inv_rpow hp.le hθ.ne']
    exact (mul_div_cancel₀ _ (hm x hx).ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (mass_le_intervalMass hm hx u ht.le) hp.le)

/-- Truncate a real length at a finite or infinite cutoff. -/
@[expose] noncomputable def capLength (T : WithTop ℝ) (r : ℝ) : ℝ :=
  WithTop.recTopCoe (C := fun _ => ℝ) r (min r) T

@[simp] theorem capLength_top (r : ℝ) : capLength ⊤ r = r := rfl

@[simp] theorem capLength_coe (t r : ℝ) : capLength t r = min r t := rfl

theorem le_capLength_iff {a r : ℝ} {T : WithTop ℝ} :
    a ≤ capLength T r ↔ a ≤ r ∧ (a : WithTop ℝ) ≤ T := by
  cases T using WithTop.recTopCoe with
  | top => simp only [capLength_top, le_top, and_true]
  | coe => simp only [capLength_coe, le_min_iff, WithTop.coe_le_coe]

theorem capLength_le (T : WithTop ℝ) (r : ℝ) : capLength T r ≤ r :=
  (le_capLength_iff.mp le_rfl).1

theorem capLength_pos {T : WithTop ℝ} {r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    0 < capLength T r := by
  cases T using WithTop.recTopCoe with
  | top => exact hr
  | coe => exact lt_min hr (WithTop.coe_pos.mp hT)

theorem measurable_log_capLength_firstCrossing (T : WithTop ℝ) :
    Measurable (fun p : Bias × ℝ => log (capLength T (firstCrossing hm hx hθ p.1 p.2))) := by
  cases T using WithTop.recTopCoe with
  | top => exact (measurable_firstCrossing hm hx hθ).log
  | coe => exact ((measurable_firstCrossing hm hx hθ).min measurable_const).log

/-- The probability measure `du_* = 2 du` in the appendix. -/
@[expose] noncomputable def biasMeasure : Measure Bias :=
  ENNReal.ofReal 2 • volume.comap (fun u : Bias => (u : ℝ))

instance : IsProbabilityMeasure biasMeasure where
  measure_univ := by
    have hu := Measure.Subtype.volume_univ
      (u := Set.Icc (1 / 4 : ℝ) (3 / 4)) measurableSet_Icc.nullMeasurableSet
    rw [biasMeasure, smul_apply, smul_eq_mul]
    rw [Measure.Subtype.volume_def] at hu
    rw [hu, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

theorem antitone_firstCrossing (u : Bias) : Antitone (firstCrossing hm hx hθ u) := by
  intro v v' hv
  have h := (firstCrossing_isLeast hm hx hθ u v).1
  exact (firstCrossing_le_iff hm hx hθ u _ _).mpr
    ⟨h.1, (exp_le_exp.mpr (neg_le_neg hv)).trans h.2⟩

private theorem log_capLength_bounded {T : WithTop ℝ} (hT : 0 < T) (a b : ℝ) :
    ∃ C : ℝ, ∀ u : Bias, ∀ v ∈ Set.Icc a b,
      |log (capLength T (firstCrossing hm hx hθ u v))| ≤ C := by
  let M := ∑ y ∈ s, m y
  let lo := capLength T ((exp (-b) / M) ^ θ⁻¹)
  let hi := (exp (-a) / m x) ^ θ⁻¹
  have hM : 0 < M := (hm x hx).trans_le (single_le_sum (fun y hy => (hm y hy).le) hx)
  have hlo : 0 < lo := capLength_pos hT (rpow_pos_of_pos (div_pos (exp_pos _) hM) _)
  refine ⟨max |log lo| |log hi|, fun u v hv => ?_⟩
  have hl : lo ≤ capLength T (firstCrossing hm hx hθ u v) := by
    obtain ⟨h₁, h₂⟩ := le_capLength_iff.mp (show lo ≤ lo from le_rfl)
    exact le_capLength_iff.mpr ⟨h₁.trans (((firstCrossing_bounds hm hx hθ u b le_rfl).1).trans
      (antitone_firstCrossing hm hx hθ u hv.2)), h₂⟩
  have hh : capLength T (firstCrossing hm hx hθ u v) ≤ hi :=
    (capLength_le _ _).trans ((antitone_firstCrossing hm hx hθ u hv.1).trans
      (firstCrossing_bounds hm hx hθ u a le_rfl).2)
  exact abs_le_max_abs_abs (log_le_log hlo hl) (log_le_log (hlo.trans_le hl) hh)

variable {T : WithTop ℝ} {k : ℝ → ℝ} {L J : ℝ}

/-- The truncated logarithm times the density is jointly integrable for
both cutoffs. The proof uses only continuity and the bounded support of `k`. -/
theorem integrable_log_firstCrossing (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) :
    Integrable (fun p : Bias × ℝ =>
      k p.2 * log (capLength T (firstCrossing hm hx hθ p.1 p.2)))
      (biasMeasure.prod volume) := by
  obtain ⟨C, hC⟩ := log_capLength_bounded hm hx hθ hT (L - J) (L + J)
  have hi : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  have hf := (hk.measurable.comp measurable_snd).mul
    (measurable_log_capLength_firstCrossing hm hx hθ T)
  refine ((hi.norm.mul_const C).comp_snd biasMeasure).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  by_cases hp : k p.2 = 0
  · rw [hp, abs_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hC p.1 p.2 (hs hp)) (abs_nonneg _)

/-- The logarithmic average `Φ` in the appendix. -/
@[expose] noncomputable def logAverage (hm : ∀ y ∈ s, 0 < m y) (hx : x ∈ s)
    (hθ : 0 < θ) (_hT : 0 < T) (_hk : Continuous k)
    (_hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) : ℝ :=
  L + θ * ∫ u, ∫ v, k v * log (capLength T (firstCrossing hm hx hθ u v)) ∂volume ∂biasMeasure

/-- The new atom weight in the appendix. -/
@[expose] noncomputable def crossingWeight (hm : ∀ y ∈ s, 0 < m y) (hx : x ∈ s)
    (hθ : 0 < θ) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (c : ℝ) : ℝ :=
  exp (c * logAverage hm hx hθ hT hk hs)

theorem crossingWeight_pos (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (c : ℝ) :
    0 < crossingWeight hm hx hθ hT hk hs c := exp_pos _

/-- The lower scale at the end of the appendix. The size condition on the cap
is required only if it is finite. -/
theorem le_capLength_firstCrossing (hT : 0 < T) {M : ℝ} (hM : ∑ y ∈ s, m y ≤ M)
    (hcut : ∀ t : ℝ, T = ↑t → exp (-L + J) ≤ M * t ^ θ)
    (u : Bias) {v : ℝ} (hv : L - J ≤ v) :
    (exp (-v) / M) ^ θ⁻¹ ≤ capLength T (firstCrossing hm hx hθ u v) := by
  refine le_capLength_iff.mpr ⟨(firstCrossing_bounds hm hx hθ u v hM).1, ?_⟩
  cases T using WithTop.recTopCoe with
  | top => exact le_top
  | coe t =>
    have hM' := (hm x hx).trans_le ((single_le_sum (fun y hy => (hm y hy).le) hx).trans hM)
    rw [WithTop.coe_le_coe, rpow_inv_le_iff_of_pos (div_pos (exp_pos _) hM').le
      (WithTop.coe_pos.mp hT).le hθ, div_le_iff₀' hM']
    exact (exp_le_exp.mpr (by linarith only [hv])).trans (hcut t rfl)

/-- Mean normalization gives `Φ ≥ -log M` for the actual averaged weight
(the appendix). No variation bound is needed in this estimate. -/
theorem neg_log_le_logAverage (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hpos : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hmean : ∫ v, k v * v = L)
    {M : ℝ} (hM : ∑ y ∈ s, m y ≤ M)
    (hcut : ∀ t : ℝ, T = ↑t → exp (-L + J) ≤ M * t ^ θ) :
    -log M ≤ logAverage hm hx hθ hT hk hs := by
  have hM' := (hm x hx).trans_le ((single_le_sum (fun y hy => (hm y hy).le) hx).trans hM)
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hi : Integrable k := hk.integrable_of_hasCompactSupport hc
  have hj : Integrable (fun v => k v * v) :=
    (hk.mul continuous_id).integrable_of_hasCompactSupport (hc.mul_right)
  have hjn : Integrable (fun v => -(k v * v)) := hj.neg
  have hi₁ : Integrable (fun p : Bias × ℝ => -(k p.2 * p.2) - k p.2 * log M)
      (biasMeasure.prod volume) := (hjn.sub (hi.mul_const (log M))).comp_snd biasMeasure
  have hi₂ := (integrable_log_firstCrossing hm hx hθ hT hk hs).const_mul θ
  have hle : (∫ p : Bias × ℝ, -(k p.2 * p.2) - k p.2 * log M ∂biasMeasure.prod volume) ≤
      ∫ p : Bias × ℝ, θ * (k p.2 * log (capLength T (firstCrossing hm hx hθ p.1 p.2)))
        ∂biasMeasure.prod volume := by
    refine integral_mono hi₁ hi₂ fun p => ?_
    change -(k p.2 * p.2) - k p.2 * log M ≤ θ * (k p.2 *
      log (capLength T (firstCrossing hm hx hθ p.1 p.2)))
    by_cases hp : k p.2 = 0
    · simp only [hp, zero_mul, neg_zero, sub_zero, mul_zero, le_refl]
    have h := le_capLength_firstCrossing hm hx hθ hT hM hcut p.1 (hs hp).1
    have hl := log_le_log (div_pos (exp_pos (-p.2)) hM')
      ((rpow_inv_le_iff_of_pos (div_pos (exp_pos _) hM').le
        (capLength_pos hT (firstCrossing_pos hm hx hθ p.1 p.2)).le hθ).mp h)
    rw [log_div (exp_pos _).ne' hM'.ne', log_exp,
      log_rpow (capLength_pos hT (firstCrossing_pos hm hx hθ p.1 p.2))] at hl
    linarith only [mul_le_mul_of_nonneg_left hl (hpos p.2)]
  rw [integral_prod _ hi₁, integral_prod _ hi₂] at hle
  dsimp only at hle
  rw [integral_const, probReal_univ, one_smul,
    integral_sub hjn (hi.mul_const _), integral_neg, hmean, integral_mul_const,
    hone, one_mul] at hle
  simp_rw [integral_const_mul] at hle
  unfold logAverage
  linarith only [hle]

/-- The cumulative integral `K` from the appendix. -/
@[expose] noncomputable def cumulative (k : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ v in Set.Iic s, k v

private theorem integral_cut_inv {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (a : ℝ) :
    (∫ t in Set.Ioc 0 b, if r ≤ t then a / t else 0) = a * (log b - log (min r b)) := by
  have he : Set.Ioc 0 b ∩ Set.Ici r = Set.Icc r b := by
    ext t
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hr.trans_le h.1, h.2⟩, h.1⟩⟩
  have hi : (fun t => if r ≤ t then a / t else 0) =
      (Set.Ici r).indicator (fun t => a / t) := by
    ext t
    simp only [Set.indicator, Set.mem_Ici]
  rw [hi, setIntegral_indicator measurableSet_Ici, he, integral_Icc_eq_integral_Ioc]
  rcases le_total r b with h | h
  · simp_rw [div_eq_mul_inv]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le h,
      integral_inv_of_pos hr hb, log_div hb.ne' hr.ne', min_eq_left h]
  · rw [Set.Ioc_eq_empty h.not_gt, setIntegral_empty, min_eq_right h, sub_self, mul_zero]

private theorem integral_cut_density (hi : Integrable k) (hone : ∫ v, k v = 1)
    (w t : ℝ) :
    (∫ v, if w ≤ v then k v / t else 0) = (1 - cumulative k w) / t := by
  have h := integral_add_compl (measurableSet_Iic (a := w)) hi
  rw [Set.compl_Iic, hone] at h
  have he : (fun v => if w ≤ v then k v / t else 0) =
      (Set.Ici w).indicator (fun v => k v / t) := by
    ext v
    simp only [Set.indicator, Set.mem_Ici]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_div,
    cumulative, ← h, add_sub_cancel_left]

private theorem integrable_crossing_section (u : Bias) (b : ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) :
    Integrable (fun p : ℝ × ℝ =>
      if firstCrossing hm hx hθ u p.1 ≤ p.2 then k p.1 / p.2 else 0)
      (volume.prod (volume.restrict (Set.Ioc 0 b))) := by
  let M := ∑ y ∈ s, m y
  let δ := (exp (-(L + J)) / M) ^ θ⁻¹
  have hM : 0 < M := (hm x hx).trans_le (single_le_sum (fun y hy => (hm y hy).le) hx)
  have hδ : 0 < δ := rpow_pos_of_pos (div_pos (exp_pos _) hM) _
  have hi : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  have hr : Measurable (fun p : ℝ × ℝ => firstCrossing hm hx hθ u p.1) :=
    (measurable_firstCrossing hm hx hθ).comp (measurable_const.prodMk measurable_fst)
  have hf : Measurable (fun p : ℝ × ℝ =>
      if firstCrossing hm hx hθ u p.1 ≤ p.2 then k p.1 / p.2 else 0) :=
    Measurable.ite (measurableSet_le hr measurable_snd)
      ((hk.measurable.comp measurable_fst).div measurable_snd) measurable_const
  refine ((hi.norm.div_const δ).comp_fst _).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  split
  next h =>
    by_cases hp : k p.1 = 0
    · simp only [hp, zero_div, norm_zero, le_refl]
    have hl : δ ≤ p.2 := (firstCrossing_bounds hm hx hθ u (L + J) le_rfl).1.trans
      ((antitone_firstCrossing hm hx hθ u (hs hp).2).trans h)
    rw [norm_div, Real.norm_of_nonneg (hδ.le.trans hl)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ hl
  next =>
    rw [norm_zero]
    exact div_nonneg (norm_nonneg _) hδ.le

/-- For fixed asymmetry, the difference between the logarithmic average
and the constant `log b` is the integral of the cumulative deficit. -/
theorem integral_cumulative_sub_one (u : Bias) {b : ℝ} (hb : 0 < b) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hone : ∫ v, k v = 1) :
    (∫ t in Set.Ioc 0 b, (cumulative k (-log (intervalMass s m x u t * t ^ θ)) - 1) / t) =
      (∫ v, k v * log (min (firstCrossing hm hx hθ u v) b)) - log b := by
  let f (v t : ℝ) := if firstCrossing hm hx hθ u v ≤ t then k v / t else 0
  have hf : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Set.Ioc 0 b))) :=
    integrable_crossing_section hm hx hθ u b hk hs
  have hi : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  have he (v : ℝ) : k v * log (min (firstCrossing hm hx hθ u v) b) =
      k v * log b - ∫ t in Set.Ioc 0 b, f v t := by
    dsimp only [f]
    rw [integral_cut_inv (firstCrossing_pos hm hx hθ u v) hb, mul_sub, sub_sub_cancel]
  have hi' : Integrable (fun v => ∫ t in Set.Ioc 0 b, f v t) := hf.integral_prod_left
  simp_rw [he]
  rw [integral_sub (hi.mul_const _) hi', integral_mul_const, hone, one_mul,
    integral_integral_swap hf, sub_right_comm, sub_self, zero_sub, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  dsimp only [f]
  simp_rw [firstCrossing_le_iff_neg_log_le hm hx hθ u _ ht.1]
  rw [integral_cut_density hi hone, ← neg_div, neg_sub]

/-- The finite-cutoff update formula in the appendix, with the original
interval and the same probability measure on the asymmetry parameter. -/
theorem logAverage_eq_integral_cumulative {b : ℝ} (hb : 0 < b) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hone : ∫ v, k v = 1) :
    logAverage hm hx hθ (WithTop.coe_pos.mpr hb) hk hs = L + θ * log b +
      θ * ∫ u, ∫ t in Set.Ioc 0 b,
        (cumulative k (-log (intervalMass s m x u t * t ^ θ)) - 1) / t ∂volume ∂biasMeasure := by
  have hi : Integrable
      (fun u => ∫ v, k v * log (min (firstCrossing hm hx hθ u v) b)) biasMeasure :=
    (integrable_log_firstCrossing hm hx hθ (WithTop.coe_pos.mpr hb) hk hs).integral_prod_left
  simp_rw [integral_cumulative_sub_one hm hx hθ _ hb hk hs hone]
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
    logAverage, mul_sub, add_assoc, add_sub_cancel]
  rfl

/-! ## Atom entries (the appendix) -/

/-- The central atom is present from time zero. -/
@[expose] noncomputable def entryTime (x y : ℝ) (u : Bias) : ℝ :=
  if x < y then (y - x) / (1 - (u : ℝ)) else (x - y) / (u : ℝ)

@[simp] theorem entryTime_self (x : ℝ) (u : Bias) : entryTime x x u = 0 := by
  rw [entryTime, ite_eq_right (lt_irrefl _), sub_self, zero_div]

theorem entryTime_pos {y : ℝ} (hy : y ≠ x) (u : Bias) : 0 < entryTime x y u := by
  rw [entryTime]
  split
  next h => exact div_pos (sub_pos.mpr h) (sub_pos.mpr (bias_lt_one u))
  next h => exact div_pos (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hy)) (bias_pos u)

theorem entryTime_le_iff (x y : ℝ) (u : Bias) (ht : 0 ≤ t) :
    entryTime x y u ≤ t ↔ x - (u : ℝ) * t ≤ y ∧ y ≤ x + (1 - (u : ℝ)) * t := by
  rw [entryTime]
  split
  next h =>
    rw [div_le_iff₀' (sub_pos.mpr (bias_lt_one u)),
      and_iff_right ((sub_le_self _ (mul_nonneg (bias_pos u).le ht)).trans h.le)]
    exact sub_le_iff_le_add'
  next h =>
    rw [div_le_iff₀' (bias_pos u),
      and_iff_left ((le_of_not_gt h).trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr (bias_lt_one u).le) ht)))]
    exact sub_le_comm

theorem intervalMass_eq_sum_entries (s : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) (u : Bias)
    (ht : 0 ≤ t) :
    intervalMass s m x u t = ∑ y ∈ s with entryTime x y u ≤ t, m y := by
  simp only [intervalMass, entryTime_le_iff _ _ _ ht]

private theorem left_entry {y : ℝ} (hy : y ≤ x) (u : Bias) :
    (u : ℝ) * entryTime x y u = x - y := by
  rw [entryTime, ite_eq_right hy.not_gt, mul_div_cancel₀ _ (bias_pos u).ne']

private theorem right_entry {y : ℝ} (hy : x < y) (u : Bias) :
    (1 - (u : ℝ)) * entryTime x y u = y - x := by
  rw [entryTime, ite_eq_left hy, mul_div_cancel₀ _ (sub_pos.mpr (bias_lt_one u)).ne']

/-- Two distinct tied entries lie on opposite sides. The formula is
symmetric under exchanging their names. -/
theorem entryTime_eq_imp {y z : ℝ} (hyz : y ≠ z) (u : Bias)
    (he : entryTime x y u = entryTime x z u) :
    (u : ℝ) = (x - min y z) / (max y z - min y z) := by
  rcases le_or_gt y x with hy | hy <;> rcases le_or_gt z x with hz | hz
  · have h := left_entry hy u
    rw [he, left_entry hz u] at h
    exact (hyz (sub_right_injective h.symm)).elim
  · have h := left_entry hy u
    rw [he] at h
    have ht : entryTime x z u = z - y := by linarith only [h, right_entry hz u]
    rw [min_eq_left (hy.trans hz.le), max_eq_right (hy.trans hz.le),
      eq_div_iff (sub_pos.mpr (hy.trans_lt hz)).ne', ← ht, h]
  · have h := right_entry hy u
    rw [he] at h
    have ht : entryTime x z u = y - z := by linarith only [h, left_entry hz u]
    rw [min_eq_right (hz.trans hy.le), max_eq_left (hz.trans hy.le),
      eq_div_iff (sub_pos.mpr (hz.trans_lt hy)).ne', ← ht, left_entry hz u]
  · have h := right_entry hy u
    rw [he, right_entry hz u] at h
    exact (hyz (sub_left_injective h.symm)).elim

/-- The excluded asymmetries in the appendix form a finite set even with
both kinds of degeneracy included. -/
theorem finite_bad_entries (s : Finset ℝ) (x : ℝ) (hT : 0 < T) :
    {u : Bias | ¬ (Set.InjOn (fun y => entryTime x y u) s ∧
      ∀ y ∈ s, (entryTime x y u : WithTop ℝ) ≠ T)}.Finite := by
  let ties := ⋃ y ∈ (s : Set ℝ), ⋃ z ∈ (s : Set ℝ),
    {u : Bias | y ≠ z ∧ entryTime x y u = entryTime x z u}
  let cuts := ⋃ y ∈ (s : Set ℝ), {u : Bias | (entryTime x y u : WithTop ℝ) = T}
  have ht : ties.Finite := by
    refine s.finite_toSet.biUnion fun y _ => s.finite_toSet.biUnion fun z _ =>
      Set.Subsingleton.finite ?_
    intro u hu v hv
    exact Subtype.ext ((entryTime_eq_imp hu.1 u hu.2).trans (entryTime_eq_imp hv.1 v hv.2).symm)
  have hc : cuts.Finite := by
    refine s.finite_toSet.biUnion fun y _ => Set.Subsingleton.finite ?_
    intro u hu v hv
    change (entryTime x y u : WithTop ℝ) = T at hu
    change (entryTime x y v : WithTop ℝ) = T at hv
    have he := WithTop.coe_eq_coe.mp (hu.trans hv.symm)
    have hp : 0 < entryTime x y v := WithTop.coe_pos.mp (hT.trans_eq hv.symm)
    apply Subtype.ext
    rcases le_or_gt y x with h | h
    · apply mul_right_cancel₀ hp.ne'
      rw [← he, left_entry h u, he, left_entry h v]
    · apply sub_right_injective (b := (1 : ℝ))
      apply mul_right_cancel₀ hp.ne'
      rw [← he, right_entry h u, he, right_entry h v]
  refine (ht.union hc).subset fun u hu => ?_
  by_contra h
  refine hu ⟨fun y hy z hz he => ?_, fun y hy he => h (Or.inr ?_)⟩
  · by_contra hne
    exact h (Or.inl (Set.mem_iUnion₂.mpr
      ⟨y, hy, Set.mem_iUnion₂.mpr ⟨z, hz, hne, he⟩⟩))
  · exact Set.mem_iUnion₂.mpr ⟨y, hy, he⟩

theorem ae_good_entries (s : Finset ℝ) (x : ℝ) (hT : 0 < T) :
    ∀ᵐ u ∂biasMeasure, Set.InjOn (fun y => entryTime x y u) s ∧
      ∀ y ∈ s, (entryTime x y u : WithTop ℝ) ≠ T := by
  have hf := finite_bad_entries s x hT
  apply Measure.ae_smul_measure
  rw [ae_iff, Measure.comap_apply _ Subtype.coe_injective
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' _ hf.measurableSet]
  exact (hf.image _).measure_zero _

/-! ## The continuous and entering terms (the appendix) -/

open scoped InnerProductSpace

/-- Strictly preceding atoms at the moment when `y` enters. -/
@[expose] noncomputable def preceding (s : Finset ℝ) (x y : ℝ) (u : Bias) : Finset ℝ :=
  s.filter (fun z => entryTime x z u < entryTime x y u)

/-- The interpolating mass `σ_q` in the appendix. -/
@[expose] noncomputable def entryMass (s : Finset ℝ) (m : ℝ → ℝ) (x y : ℝ)
    (u : Bias) (q : ℝ) : ℝ :=
  (∑ z ∈ preceding s x y u, m z) + q

include hm hx in
theorem entryMass_pos {y q : ℝ} (hy : y ≠ x) (u : Bias) (hq : 0 ≤ q) :
    0 < entryMass s m x y u q := by
  refine add_pos_of_pos_of_nonneg (sum_pos (fun z hz => hm z (mem_filter.mp hz).1) ?_) hq
  exact ⟨x, mem_filter.mpr ⟨hx, (entryTime_self x u).trans_lt (entryTime_pos hy u)⟩⟩

theorem entryMass_eq_intervalMass {y : ℝ} (hy : y ∈ s) (hne : y ≠ x) (u : Bias)
    (hinj : Set.InjOn (fun z => entryTime x z u) s) :
    entryMass s m x y u (m y) = intervalMass s m x u (entryTime x y u) := by
  have he : s.filter (fun z => entryTime x z u ≤ entryTime x y u) =
      insert y (preceding s x y u) := by
    ext z
    simp only [mem_filter, mem_insert, preceding]
    constructor
    · rintro ⟨hz, h⟩
      rcases h.eq_or_lt with he | hl
      · exact Or.inl (hinj hz hy he)
      · exact Or.inr ⟨hz, hl⟩
    · rintro (rfl | ⟨hz, hl⟩)
      · exact ⟨hy, le_rfl⟩
      · exact ⟨hz, hl.le⟩
  have hn : y ∉ preceding s x y u := fun h => (mem_filter.mp h).2.false
  rw [entryMass, intervalMass_eq_sum_entries _ _ _ _ (entryTime_pos hne u).le,
    he, sum_insert hn, add_comm]

/-- Lengths strictly before the cutoff, including the case `T = ∞`. -/
@[expose] def lengthRange (T : WithTop ℝ) : Set ℝ :=
  {t | 0 < t ∧ (t : WithTop ℝ) < T}

@[simp] theorem lengthRange_top : lengthRange ⊤ = Set.Ioi 0 := by
  ext t
  simp only [lengthRange, Set.mem_ofPred_eq, WithTop.coe_lt_top, and_true, Set.mem_Ioi]

@[simp] theorem lengthRange_coe (b : ℝ) : lengthRange b = Set.Ioo 0 b := by
  ext t
  simp only [lengthRange, Set.mem_ofPred_eq, WithTop.coe_lt_coe, Set.mem_Ioo]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The interior operator `H` (the appendix), with full mass at the center. -/
@[expose] noncomputable def interiorAverage (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (T : WithTop ℝ) (Z : ℝ → E) (x : ℝ) : E :=
  θ • ∫ u, ∫ t in lengthRange T,
    let σ := intervalMass s m x u t
    (k (-log (σ * t ^ θ)) / (σ * t)) •
      (∑ y ∈ s with x - (u : ℝ) * t ≤ y ∧ y ≤ x + (1 - (u : ℝ)) * t, m y • Z y)
    ∂volume ∂biasMeasure

/-- The interpolated vector mean `Z̄_q` at entry (the appendix). -/
@[expose] noncomputable def entryMean (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E)
    (x y : ℝ) (u : Bias) (q : ℝ) : E :=
  (entryMass s m x y u q)⁻¹ • ((∑ z ∈ preceding s x y u, m z • Z z) + q • Z y)

/-- The density of the drop along one interpolated atom. -/
@[expose] noncomputable def entryDensity (s : Finset ℝ) (m k : ℝ → ℝ) (θ x y : ℝ)
    (u : Bias) (q : ℝ) : ℝ :=
  k (-log (entryMass s m x y u q * entryTime x y u ^ θ)) / entryMass s m x y u q

/-- The edge operator `B_Y` in the appendix. The vector field `Y`
depends on the asymmetry parameter and on both atoms. -/
@[expose] noncomputable def edgeAverage (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (x : ℝ) : ℝ :=
  ∫ u, ∑ y ∈ s with y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T,
    ∫ q in Set.Ioc 0 (m y),
      entryDensity s m k θ x y u q * ⟪Y u x y, Z y - entryMean s m Z x y u q⟫_ℝ
    ∂volume ∂biasMeasure

include hm hx in
theorem entryMean_const {y q : ℝ} (hy : y ≠ x) (u : Bias) (hq : 0 ≤ q) (e : E) :
    entryMean s m (fun _ => e) x y u q = e := by
  have hp := entryMass_pos hm hx hy u hq
  rw [entryMean, ← sum_smul, ← add_smul]
  exact inv_smul_smul₀ hp.ne' e

include hm hx in
/-- Each entering value agrees with the interpolated mean for a constant
field, so the entire edge operator vanishes on constants. -/
theorem edgeAverage_const (k : ℝ → ℝ) (θ : ℝ) (T : WithTop ℝ)
    (Y : Bias → ℝ → ℝ → E) (e : E) :
    edgeAverage s m k θ T Y (fun _ => e) x = 0 := by
  unfold edgeAverage
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
  refine sum_eq_zero fun y hy => setIntegral_eq_zero_of_forall_eq_zero fun q hq => ?_
  rw [entryMean_const hm hx (mem_filter.mp hy).2.1 u hq.1.le, sub_self, inner_zero_right,
    mul_zero]

/-- The scalar sum `A` in the appendix. -/
@[expose] noncomputable def edgeMass (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (T : WithTop ℝ) (x : ℝ) : ℝ :=
  ∫ u, ∑ y ∈ s with y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T,
    ∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q ∂volume ∂biasMeasure

private theorem integral_eq_cumulative_sub (hi : Integrable k) (a b : ℝ) :
    (∫ t in a..b, k t) = cumulative k b - cumulative k a := by
  have he {p q : ℝ} (h : p ≤ q) :
      cumulative k q = cumulative k p + ∫ t in p..q, k t := by
    rw [intervalIntegral.integral_of_le h, cumulative, ← Set.Iic_union_Ioc_eq_Iic h,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi.integrableOn
        hi.integrableOn, cumulative]
  rcases le_total a b with h | h
  · rw [he h, add_sub_cancel_left]
  · rw [he h, intervalIntegral.integral_symm, sub_add_cancel_left]

private theorem integral_drop {a b : ℝ} (hab : a ≤ b) (hk : Continuous k) (hi : Integrable k)
    (F G : ℝ → ℝ) (hd : ∀ t ∈ Set.Icc a b, HasDerivAt F (-(G t)) t)
    (hc : ContinuousOn G (Set.Icc a b)) :
    (∫ t in Set.Ioc a b, k (F t) * G t) = cumulative k (F a) - cumulative k (F b) := by
  have hs : ∀ t ∈ Set.uIcc a b, HasDerivAt F (-(G t)) t := by
    rw [Set.uIcc_of_le hab]
    exact hd
  have h := intervalIntegral.integral_comp_mul_deriv (f' := fun t => -(G t)) hs
    (by rw [Set.uIcc_of_le hab]; exact hc.neg) hk
  rw [integral_eq_cumulative_sub hi, intervalIntegral.integral_of_le hab] at h
  simp only [Function.comp_apply, mul_neg, integral_neg] at h
  exact neg_injective (by rw [h, neg_sub])

/-- The drop in `K` from adding a positive mass at a fixed positive time.
This is the change of variables in the appendix. -/
theorem integral_add_mass (hk : Continuous k) (hi : Integrable k)
    {σ d a : ℝ} (hσ : 0 < σ) (hd : 0 < d) (ha : 0 ≤ a) :
    (∫ q in Set.Ioc 0 a, k (-log ((σ + q) * d)) / (σ + q)) =
      cumulative k (-log (σ * d)) - cumulative k (-log ((σ + a) * d)) := by
  let F (q : ℝ) := -log ((σ + q) * d)
  let G (q : ℝ) := (σ + q)⁻¹
  have hp (q : ℝ) (hq : q ∈ Set.Icc 0 a) := add_pos_of_pos_of_nonneg hσ hq.1
  have hder : ∀ q ∈ Set.Icc 0 a, HasDerivAt F (-(G q)) q := by
    intro q hq
    have h := (((hasDerivAt_id' q).const_add σ).mul_const d).log (mul_pos (hp q hq) hd).ne'
    have h' : (1 * d) / ((σ + q) * d) = G q := by
      rw [mul_div_mul_right _ _ hd.ne', one_div]
    rw [h'] at h
    exact h.neg
  have hc : ContinuousOn G (Set.Icc 0 a) :=
    (continuous_const.add continuous_id').continuousOn.inv₀ (fun q hq => (hp q hq).ne')
  simpa only [F, G, add_zero, div_eq_mul_inv] using integral_drop ha hk hi F G hder hc

include hm hx in
/-- At each entry outside the exceptional set, the jump is exactly the
difference between the values before and after the full atom is included. -/
theorem integral_entryDensity {y : ℝ} (hy : y ∈ s) (hne : y ≠ x) (u : Bias)
    (hinj : Set.InjOn (fun z => entryTime x z u) s) (hk : Continuous k) (hi : Integrable k)
    (θ : ℝ) :
    (∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q) =
      cumulative k (-log (entryMass s m x y u 0 * entryTime x y u ^ θ)) -
      cumulative k (-log (intervalMass s m x u (entryTime x y u) * entryTime x y u ^ θ)) := by
  have hp := entryMass_pos hm hx hne u (le_refl 0)
  rw [entryMass, add_zero] at hp
  rw [← entryMass_eq_intervalMass hy hne u hinj]
  simp only [entryDensity, entryMass, add_zero]
  exact integral_add_mass hk hi hp (rpow_pos_of_pos (entryTime_pos hne u) _) (hm y hy).le

/-- Between entries the logarithmic speed contributes `θ k(U) / t`
(the appendix). -/
theorem integral_fixed_mass (hk : Continuous k) (hi : Integrable k)
    {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hab : a ≤ b) (θ : ℝ) :
    (∫ t in Set.Ioc a b, k (-log (σ * t ^ θ)) * (θ / t)) =
      cumulative k (-log (σ * a ^ θ)) - cumulative k (-log (σ * b ^ θ)) := by
  refine integral_drop hab hk hi (fun t => -log (σ * t ^ θ)) (fun t => θ / t) ?_ ?_
  · intro t ht
    have ht' := ha.trans_le ht.1
    have hd := (((hasDerivAt_id' t).rpow_const (p := θ) (Or.inl ht'.ne')).const_mul σ).log
      (mul_pos hσ (rpow_pos_of_pos ht' θ)).ne'
    have he : σ * (1 * θ * t ^ (θ - 1)) / (σ * t ^ θ) = θ / t := by
      rw [rpow_sub_one ht'.ne']
      have hp := rpow_pos_of_pos ht' θ
      field_simp
    rw [he] at hd
    exact hd.neg
  · exact continuousOn_const.div continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')

private theorem sum_integral_jumps (s : Finset ℝ) (r f P D : ℝ → ℝ)
    (hinj : Set.InjOn r s)
    (hgap : ∀ a b : ℝ, 0 ≤ a → a < b → (∀ y ∈ s, a < r y → b ≤ r y) →
      IntegrableOn f (Set.Ioc a b) ∧ (∫ t in Set.Ioc a b, f t) = P a - D b)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (∫ t in Set.Ioc a b, f t) +
      (∑ y ∈ s with a < r y ∧ r y < b, (D (r y) - P (r y))) = P a - D b := by
  let J (y : ℝ) := D (r y) - P (r y)
  suffices ∀ S : Finset ℝ, ∀ c : ℝ, 0 ≤ c → c < b →
      S = s.filter (fun y => c < r y ∧ r y < b) →
      IntegrableOn f (Set.Ioc c b) ∧ (∫ t in Set.Ioc c b, f t) +
        ∑ y ∈ S, J y = P c - D b from (this _ a ha hab rfl).2
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro c hc hcb hS
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h] at hS ⊢
      rw [sum_empty, add_zero]
      exact hgap c b hc hcb fun y hy hcy =>
        le_of_not_gt fun hyb => filter_eq_empty_iff.mp hS.symm hy ⟨hcy, hyb⟩
    obtain ⟨y, hy, hmin⟩ := S.exists_min_image r h
    have hmem (z : ℝ) : z ∈ S ↔ z ∈ s ∧ c < r z ∧ r z < b := by rw [hS, mem_filter]
    obtain ⟨hys, hcy, hyb⟩ := (hmem y).mp hy
    have hrest : S.erase y = s.filter (fun z => r y < r z ∧ r z < b) := by
      ext z
      rw [mem_erase, hmem, mem_filter]
      constructor
      · rintro ⟨hne, hz, hcz, hzb⟩
        refine ⟨hz, (hmin z ((hmem z).mpr ⟨hz, hcz, hzb⟩)).lt_of_ne ?_, hzb⟩
        exact fun he => hne (hinj hz hys he.symm)
      · rintro ⟨hz, hyz, hzb⟩
        exact ⟨fun he => hyz.ne (congrArg r he.symm), hz, hcy.trans hyz, hzb⟩
    obtain ⟨hi, he⟩ := ih _ (erase_ssubset hy) (r y) (hc.trans hcy.le) hyb hrest
    obtain ⟨hi', he'⟩ := hgap c (r y) hc hcy (fun z hz hcz => by
      rcases lt_or_ge (r z) b with hzb | hzb
      · exact hmin z ((hmem z).mpr ⟨hz, hcz, hzb⟩)
      · exact hyb.le.trans hzb)
    rw [← Set.Ioc_union_Ioc_eq_Ioc hcy.le hyb.le,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi' hi,
      ← add_sum_erase S J hy, he']
    refine ⟨hi'.union hi, ?_⟩
    change P c - D (r y) + _ + (D (r y) - P (r y) + _) = _
    linarith only [he]

private theorem fixed_mass_gap (hk : Continuous k) (hi : Integrable k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hone : ∫ v, k v = 1)
    {σ a b : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (ha : 0 ≤ a) (hab : a < b) :
    let f := fun t : ℝ => k (-log (σ * t ^ θ)) * (θ / t)
    IntegrableOn f (Set.Ioc a b) ∧ (∫ t in Set.Ioc a b, f t) =
      (if a = 0 then 1 else cumulative k (-log (σ * a ^ θ))) -
      cumulative k (-log (σ * b ^ θ)) := by
  intro f
  have hint {c : ℝ} (hc : 0 < c) : IntegrableOn f (Set.Ioc c b) := by
    have hc' : ContinuousOn f (Set.Icc c b) := by
      have hp (t : ℝ) (ht : t ∈ Set.Icc c b) := hc.trans_le ht.1
      refine ContinuousOn.mul (hk.comp_continuousOn ?_)
        (continuousOn_const.div continuousOn_id (fun t ht => (hp t ht).ne'))
      exact ((continuousOn_const.mul (continuousOn_id.rpow_const (fun _ _ => Or.inr hθ.le))).log
        (fun t ht => (mul_pos hσ (rpow_pos_of_pos (hp t ht) _)).ne')).neg
    exact hc'.integrableOn_Icc.mono Set.Ioc_subset_Icc_self le_rfl
  rcases ha.eq_or_lt with he | hp
  · subst a
    let d := min b ((exp (-(L + J + 1)) / σ) ^ θ⁻¹)
    have hd : 0 < d := lt_min hab (rpow_pos_of_pos (div_pos (exp_pos _) hσ) _)
    have hdb : d ≤ b := min_le_left _ _
    have hlarge (t : ℝ) (ht : t ∈ Set.Ioc 0 d) : L + J < -log (σ * t ^ θ) := by
      have h := (le_rpow_inv_iff_of_pos ht.1.le (div_pos (exp_pos _) hσ).le hθ).mp
        (ht.2.trans (min_le_right b ((exp (-(L + J + 1)) / σ) ^ θ⁻¹)))
      have hl := log_le_log (mul_pos hσ (rpow_pos_of_pos ht.1 _)) ((le_div_iff₀' hσ).mp h)
      rw [log_exp] at hl
      linarith only [hl]
    have hz : ∀ t ∈ Set.Ioc 0 d, f t = 0 := by
      intro t ht
      have h : k (-log (σ * t ^ θ)) = 0 :=
        Classical.byContradiction fun hn => (hlarge t ht).not_ge (hs hn).2
      exact mul_eq_zero_of_left h _
    have hz' : IntegrableOn f (Set.Ioc 0 d) :=
      integrableOn_zero.congr_fun (fun t ht => (hz t ht).symm) measurableSet_Ioc
    have hK : cumulative k (-log (σ * d ^ θ)) = 1 := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hone
      exact fun v hv => Classical.byContradiction fun hn =>
        hv ((hs hn).2.trans (hlarge d ⟨hd, le_rfl⟩).le)
    rw [← Set.Ioc_union_Ioc_eq_Ioc hd.le hdb, setIntegral_union
      (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hz' (hint hd),
      setIntegral_eq_zero_of_forall_eq_zero hz, zero_add, ite_eq_left rfl, ← hK]
    exact ⟨hz'.union (hint hd), integral_fixed_mass hk hi hσ hd hdb θ⟩
  · rw [ite_eq_right hp.ne']
    exact ⟨hint hp, integral_fixed_mass hk hi hσ hp hab.le θ⟩

include hm hx in
/-- Conservation of the total decrease for every nonexceptional asymmetry
and every positive finite cutoff (the appendix). -/
theorem interior_add_entries (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hone : ∫ v, k v = 1)
    (hθ : 0 < θ) (u : Bias) (hinj : Set.InjOn (fun y => entryTime x y u) s)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ y ∈ s, entryTime x y u ≠ b) :
    (∫ t in Set.Ioc 0 b, k (-log (intervalMass s m x u t * t ^ θ)) * (θ / t)) +
      (∑ y ∈ s with y ≠ x ∧ entryTime x y u < b,
        ∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q) =
      1 - cumulative k (-log (intervalMass s m x u b * b ^ θ)) := by
  let r (y : ℝ) := entryTime x y u
  let f (t : ℝ) := k (-log (intervalMass s m x u t * t ^ θ)) * (θ / t)
  let P (t : ℝ) := if t = 0 then 1 else cumulative k (-log (intervalMass s m x u t * t ^ θ))
  let D (t : ℝ) := cumulative k (-log ((∑ z ∈ s with r z < t, m z) * t ^ θ))
  have hi : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  have hgap (a d : ℝ) (ha : 0 ≤ a) (had : a < d)
      (hg : ∀ y ∈ s, a < r y → d ≤ r y) :
      IntegrableOn f (Set.Ioc a d) ∧ (∫ t in Set.Ioc a d, f t) = P a - D d := by
    let σ := intervalMass s m x u a
    have hσ : 0 < σ := (hm x hx).trans_le (mass_le_intervalMass hm hx u ha)
    have he : σ = ∑ z ∈ s with r z < d, m z := by
      rw [show σ = _ from intervalMass_eq_sum_entries s m x u ha]
      refine sum_congr (filter_congr fun y hy => ?_) (fun _ _ => rfl)
      exact ⟨fun h => h.trans_lt had, fun h => le_of_not_gt (fun h' => h.not_ge (hg y hy h'))⟩
    let g (t : ℝ) := k (-log (σ * t ^ θ)) * (θ / t)
    have hfg : Set.EqOn g f (Set.Ioo a d) := by
      intro t ht
      have hmass : intervalMass s m x u t = σ := by
        rw [intervalMass_eq_sum_entries _ _ _ _ (ha.trans ht.1.le),
          show σ = _ from intervalMass_eq_sum_entries s m x u ha]
        refine sum_congr (filter_congr fun y hy => ?_) (fun _ _ => rfl)
        exact ⟨fun h => le_of_not_gt (fun h' => ht.2.not_ge ((hg y hy h').trans h)),
          fun h => h.trans ht.1.le⟩
      dsimp only [g, f]
      rw [hmass]
    obtain ⟨hi', he'⟩ := fixed_mass_gap hk hi hs hone hσ hθ ha had
    refine ⟨(integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr
      (((integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mp hi').congr_fun hfg
        measurableSet_Ioo), ?_⟩
    rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hfg.symm,
      ← integral_Ioc_eq_integral_Ioo]
    dsimp only [D]
    rw [← he]
    exact he'
  have h := sum_integral_jumps s r f P D hinj hgap (le_refl 0) hb
  have he : (s.filter fun y => 0 < r y ∧ r y < b) =
      s.filter fun y => y ≠ x ∧ entryTime x y u < b := by
    refine filter_congr fun y _ => and_congr ?_ Iff.rfl
    exact ⟨fun hy he => hy.ne ((congrArg r he).trans (entryTime_self x u)).symm,
      fun hy => entryTime_pos hy u⟩
  have hd : D b = cumulative k (-log (intervalMass s m x u b * b ^ θ)) := by
    rw [intervalMass_eq_sum_entries _ _ _ _ hb.le]
    have he' : (s.filter fun y => r y < b) = s.filter fun y => entryTime x y u ≤ b :=
      filter_congr fun y hy => (lt_iff_le_and_ne.trans (and_iff_left (hcut y hy)))
    dsimp only [D]
    rw [he']
  rw [he, hd, show P 0 = 1 from ite_eq_left rfl] at h
  refine Eq.trans (congrArg ((∫ t in Set.Ioc 0 b, f t) + ·) (sum_congr rfl ?_)) h
  intro y hy
  obtain ⟨hys, hne, _⟩ := mem_filter.mp hy
  rw [integral_entryDensity hm hx hys hne u hinj hk hi θ]
  dsimp only [P, D, entryMass, preceding, r]
  rw [add_zero, ite_eq_right (entryTime_pos hne u).ne']

include hm hx in
/-- There is no residual term when the cutoff is infinite. -/
theorem interior_add_entries_top (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hone : ∫ v, k v = 1)
    (hθ : 0 < θ) (u : Bias) (hinj : Set.InjOn (fun y => entryTime x y u) s) :
    (∫ t in Set.Ioi 0, k (-log (intervalMass s m x u t * t ^ θ)) * (θ / t)) +
      (∑ y ∈ s with y ≠ x, ∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q) = 1 := by
  obtain ⟨y, _, hmax⟩ := s.exists_max_image (fun z => entryTime x z u) ⟨x, hx⟩
  let c := (exp (-(L - J) + 1) / m x) ^ θ⁻¹
  have hc : 0 < c := rpow_pos_of_pos (div_pos (exp_pos _) (hm x hx)) _
  let b := max c (entryTime x y u + 1)
  have hcb : c ≤ b := le_max_left _ _
  have hb := hc.trans_le hcb
  have hl (z : ℝ) (hz : z ∈ s) : entryTime x z u < b :=
    ((hmax z hz).trans_lt (lt_add_one _)).trans_le (le_max_right _ _)
  have he (t : ℝ) (ht : b ≤ t) : -log (intervalMass s m x u t * t ^ θ) < L - J := by
    have hpt := hb.trans_le ht
    have h := (rpow_inv_le_iff_of_pos (div_pos (exp_pos _) (hm x hx)).le hpt.le hθ).mp
      (hcb.trans ht)
    have h' := log_le_log (exp_pos _) (((div_le_iff₀' (hm x hx)).mp h).trans
      (mul_le_mul_of_nonneg_right (mass_le_intervalMass hm hx u hpt.le)
        (rpow_nonneg hpt.le θ)))
    rw [log_exp] at h'
    linarith only [h']
  have hK : cumulative k (-log (intervalMass s m x u b * b ^ θ)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
    by_contra hn
    exact (he b le_rfl).not_ge ((hs hn).1.trans hv)
  have h := interior_add_entries hm hx hk hs hone hθ u hinj hb (fun z hz => (hl z hz).ne)
  have hf : (s.filter fun z => z ≠ x ∧ entryTime x z u < b) = s.filter (· ≠ x) :=
    filter_congr fun z hz => and_iff_left (hl z hz)
  rw [hK, sub_zero, hf] at h
  refine Eq.trans (congrArg (· + _) ?_) h
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Set.Ioc_subset_Ioi_self (fun t ht => ?_)
  have hbt : b ≤ t := le_of_not_gt fun h' => ht.2 ⟨ht.1, h'.le⟩
  refine mul_eq_zero_of_left ?_ _
  exact Classical.byContradiction fun hn => (he t hbt).not_ge (hs hn).1

theorem measurableSet_lengthRange (T : WithTop ℝ) : MeasurableSet (lengthRange T) := by
  cases T using WithTop.recTopCoe with
  | top => rw [lengthRange_top]; exact measurableSet_Ioi
  | coe => rw [lengthRange_coe]; exact measurableSet_Ioo

include hm hx in
theorem interiorAverage_one (k : ℝ → ℝ) (θ : ℝ) (T : WithTop ℝ) :
    interiorAverage s m k θ T (fun _ => (1 : ℝ)) x =
      ∫ u, ∫ t in lengthRange T,
        k (-log (intervalMass s m x u t * t ^ θ)) * (θ / t) ∂volume ∂biasMeasure := by
  unfold interiorAverage
  simp only [smul_eq_mul, mul_one]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_lengthRange T) fun t ht => ?_
  have hσ := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht.1.le)
  change θ * (k _ / (intervalMass s m x u t * t) * intervalMass s m x u t) = _
  have ht' : 0 < t := ht.1
  field_simp

/-- The remaining cumulative mass at the cutoff from the appendix. -/
@[expose] noncomputable def residualMass (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (T : WithTop ℝ) (x : ℝ) (u : Bias) : ℝ :=
  WithTop.recTopCoe (C := fun _ => ℝ) 0
    (fun b => cumulative k (-log (intervalMass s m x u b * b ^ θ))) T

@[simp] theorem residualMass_top (s : Finset ℝ) (m k : ℝ → ℝ) (θ x : ℝ) (u : Bias) :
    residualMass s m k θ ⊤ x u = 0 := rfl

@[simp] theorem residualMass_coe (s : Finset ℝ) (m k : ℝ → ℝ) (θ x b : ℝ) (u : Bias) :
    residualMass s m k θ b x u = cumulative k (-log (intervalMass s m x u b * b ^ θ)) := rfl

private theorem measurable_intervalMass {α : Type*} [MeasurableSpace α] {u t : α → ℝ}
    (hu : Measurable u) (ht : Measurable t) (s : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) :
    Measurable (fun p => intervalMass s m x (u p) (t p)) := by
  simp only [intervalMass, sum_filter]
  refine Finset.measurable_fun_sum _ fun y _ => Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le (measurable_const.sub (hu.mul ht)) measurable_const).inter
    (measurableSet_le measurable_const
      (measurable_const.add ((measurable_const.sub hu).mul ht)))

private theorem measurable_interior_mass (s : Finset ℝ) (m : ℝ → ℝ) (x θ : ℝ)
    (T : WithTop ℝ) (hk : Continuous k) :
    StronglyMeasurable (fun u : Bias => ∫ t in lengthRange T,
      k (-log (intervalMass s m x u t * t ^ θ)) * (θ / t)) := by
  have hu : Measurable (fun p : Bias × ℝ => (p.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hσ := measurable_intervalMass hu measurable_snd s m x
  have h : Measurable (fun p : Bias × ℝ =>
      k (-log (intervalMass s m x p.1 p.2 * p.2 ^ θ)) * (θ / p.2)) :=
    (hk.measurable.comp (hσ.mul (measurable_snd.pow_const θ)).log.neg).mul
      (measurable_const.div measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'

private theorem integrable_residualMass (s : Finset ℝ) (m : ℝ → ℝ) (x θ : ℝ)
    (T : WithTop ℝ) (hi : Integrable k) (hpos : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    Integrable (residualMass s m k θ T x) biasMeasure ∧
      ∀ u, 0 ≤ residualMass s m k θ T x u := by
  cases T using WithTop.recTopCoe with
  | top => exact ⟨integrable_const 0, fun _ => le_rfl⟩
  | coe b =>
    have hK : Monotone (cumulative k) := by
      intro a b hab
      exact integral_mono_measure (Measure.restrict_mono (Set.Iic_subset_Iic.mpr hab) le_rfl)
        (Filter.Eventually.of_forall hpos) hi.restrict
    have hσ : Measurable (fun u : Bias => intervalMass s m x u b) :=
      measurable_intervalMass measurable_subtype_coe measurable_const s m x
    have hp (v : ℝ) : 0 ≤ cumulative k v := integral_nonneg hpos
    refine ⟨(integrable_const (1 : ℝ)).mono'
      (hK.measurable.comp (hσ.mul measurable_const).log.neg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_), fun u => hp _⟩
    rw [residualMass_coe, Real.norm_of_nonneg (hp _), ← hone]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall hpos)

include hm hx in
/-- Conservation of the averaged mass in the appendix, with the
untruncated identity obtained by setting `T = ⊤`. -/
theorem interiorAverage_one_add_edgeMass (hθ : 0 < θ) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hpos : ∀ v, 0 ≤ k v)
    (hone : ∫ v, k v = 1) :
    interiorAverage s m k θ T (fun _ => (1 : ℝ)) x + edgeMass s m k θ T x =
      1 - ∫ u, residualMass s m k θ T x u ∂biasMeasure := by
  let H (u : Bias) := ∫ t in lengthRange T,
    k (-log (intervalMass s m x u t * t ^ θ)) * (θ / t)
  let A (u : Bias) := ∑ y ∈ s with y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T,
    ∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q
  let D := residualMass s m k θ T x
  have he : ∀ᵐ u ∂biasMeasure, H u + A u = 1 - D u := by
    refine (ae_good_entries s x hT).mono fun u hu => ?_
    dsimp only [H, A, D]
    cases T using WithTop.recTopCoe with
    | top =>
      simp only [lengthRange_top, WithTop.coe_lt_top, and_true, residualMass_top, sub_zero]
      exact interior_add_entries_top hm hx hk hs hone hθ u hu.1
    | coe b =>
      simp only [lengthRange_coe, WithTop.coe_lt_coe, residualMass_coe]
      rw [← integral_Ioc_eq_integral_Ioo]
      exact interior_add_entries hm hx hk hs hone hθ u hu.1 (WithTop.coe_pos.mp hT)
        (fun y hy he => hu.2 y hy (WithTop.coe_eq_coe.mpr he))
  have hi : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  obtain ⟨hiD, hpD⟩ := integrable_residualMass s m x θ T hi hpos hone
  have hpH (u : Bias) : 0 ≤ H u :=
    setIntegral_nonneg (measurableSet_lengthRange T) fun t ht =>
      mul_nonneg (hpos _) (div_nonneg hθ.le ht.1.le)
  have hpA (u : Bias) : 0 ≤ A u := by
    refine sum_nonneg fun y hy => setIntegral_nonneg measurableSet_Ioc fun q hq => ?_
    exact div_nonneg (hpos _) (entryMass_pos hm hx (mem_filter.mp hy).2.1 u hq.1.le).le
  have hiH : Integrable H biasMeasure := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_interior_mass s m x θ T hk).aestronglyMeasurable (he.mono fun u hu => ?_)
    rw [Real.norm_of_nonneg (hpH u)]
    exact (le_add_of_nonneg_right (hpA u)).trans (hu.le.trans (sub_le_self _ (hpD u)))
  have hiA : Integrable A biasMeasure := by
    refine (((integrable_const (1 : ℝ)).sub hiD).sub hiH).congr (he.mono fun u hu => ?_)
    exact sub_eq_of_eq_add' hu.symm
  rw [interiorAverage_one hm hx]
  change (∫ u, H u ∂biasMeasure) + (∫ u, A u ∂biasMeasure) = _
  rw [← integral_add hiH hiA, integral_congr_ae he, integral_sub (integrable_const _) hiD,
    integral_const, probReal_univ, one_smul]

include hm hx in
theorem interiorAverage_one_add_edgeMass_le_one (hθ : 0 < θ) (hT : 0 < T)
    (hk : Continuous k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hpos : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    interiorAverage s m k θ T (fun _ => (1 : ℝ)) x + edgeMass s m k θ T x ≤ 1 := by
  rw [interiorAverage_one_add_edgeMass hm hx hθ hT hk hs hpos hone]
  have hi : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  exact sub_le_self _ (integral_nonneg (integrable_residualMass s m x θ T hi hpos hone).2)

include hm hx in
theorem interiorAverage_one_add_edgeMass_top (hθ : 0 < θ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hpos : ∀ v, 0 ≤ k v)
    (hone : ∫ v, k v = 1) :
    interiorAverage s m k θ ⊤ (fun _ => (1 : ℝ)) x + edgeMass s m k θ ⊤ x = 1 := by
  rw [interiorAverage_one_add_edgeMass hm hx hθ (WithTop.coe_lt_top 0) hk hs hpos hone]
  simp only [residualMass_top, integral_zero, sub_zero]

end RemovableSingularityLean.OrderedLine
