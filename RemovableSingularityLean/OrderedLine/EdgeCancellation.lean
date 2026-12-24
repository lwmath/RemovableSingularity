/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.OperatorBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation at the endpoints in mass coordinates

Appendix. We give each atom a half-open interval of its
own mass. On a right entry, translation of the admitted mass variable
splits the edge integral into the two one-sided terms of the manuscript.
-/

public section

open Finset MeasureTheory Real Filter
open scoped InnerProductSpace Topology

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E]
variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y a b ξ q θ : ℝ} {u : Bias}

/-- Mass strictly to the left of the cut at `x`. -/
@[expose] noncomputable def massStart (s : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ y ∈ s with y < x, m y

/-- At each shared endpoint take the value on its right. -/
@[expose] noncomputable def massCell (s : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  Set.Ico (massStart s m x) (massStart s m x + m x)

/-- A field on the atoms as a step function on the mass axis, extended by zero. -/
@[expose] noncomputable def massStep (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E) (ξ : ℝ) : E :=
  ∑ y ∈ s, (massCell s m y).indicator (fun _ => Z y) ξ

theorem massStart_sub (s : Finset ℝ) (m : ℝ → ℝ) (hab : a ≤ b) :
    massStart s m b - massStart s m a = ∑ z ∈ s with a ≤ z ∧ z < b, m z := by
  have h := sum_filter_add_sum_filter_not (s.filter (· < b)) (· < a) m
  rw [filter_filter, filter_filter,
    show (s.filter fun z => z < b ∧ z < a) = s.filter (· < a) from
      filter_congr fun z _ => and_iff_right_of_imp fun hz => hz.trans_le hab,
    show (s.filter fun z => z < b ∧ ¬ z < a) = s.filter (fun z => a ≤ z ∧ z < b) from
      filter_congr fun z _ => by rw [not_lt, and_comm]] at h
  exact sub_eq_iff_eq_add'.mpr h.symm

variable (hm : ∀ z ∈ s, 0 < m z)

include hm in
theorem monotone_massStart : Monotone (massStart s m) := by
  intro a b hab
  rw [← sub_nonneg, massStart_sub s m hab]
  exact sum_nonneg fun z hz => (hm z (mem_filter.mp hz).1).le

include hm in
theorem massStart_add_le (hx : x ∈ s) (hxy : x < y) :
    massStart s m x + m x ≤ massStart s m y := by
  rw [add_comm, ← le_sub_iff_add_le, massStart_sub s m hxy.le]
  exact single_le_sum (f := m) (fun z hz => (hm z (mem_filter.mp hz).1).le)
    (mem_filter.mpr ⟨hx, le_rfl, hxy⟩)

include hm in
theorem massStep_eq (Z : ℝ → E) (hx : x ∈ s) (hξ : ξ ∈ massCell s m x) :
    massStep s m Z ξ = Z x := by
  unfold massStep
  rw [sum_eq_single_of_mem x hx, Set.indicator_of_mem hξ]
  intro y hy hne
  refine Set.indicator_of_notMem (fun hy' => ?_) _
  rcases hne.lt_or_gt with h | h
  · exact hy'.2.not_ge ((massStart_add_le hm hy h).trans hξ.1)
  · exact hξ.2.not_ge ((massStart_add_le hm hx h).trans hy'.1)

private theorem integrable_massCell (s : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) (v : E) :
    Integrable ((massCell s m x).indicator (fun _ => v)) := by
  unfold massCell
  exact (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ico

theorem integrable_massStep (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E) :
    Integrable (massStep s m Z) :=
  integrable_finsetSum s fun y _ => integrable_massCell s m y (Z y)

theorem massStep_eq_zero (s : Finset ℝ) (m : ℝ → ℝ) (W : ℝ → E)
    (h : ¬∃ y ∈ s, ξ ∈ massCell s m y) :
    massStep s m W ξ = 0 :=
  sum_eq_zero fun y hy => Set.indicator_of_notMem (fun hξ => h ⟨y, hy, hξ⟩) _

include hm in
theorem massStep_norm_sq (Z : ℝ → E) (ξ : ℝ) :
    ‖massStep s m Z ξ‖ ^ 2 = massStep s m (fun y => ‖Z y‖ ^ 2) ξ := by
  by_cases h : ∃ y ∈ s, ξ ∈ massCell s m y
  · obtain ⟨y, hy, hξ⟩ := h
    rw [massStep_eq hm _ hy hξ, massStep_eq hm _ hy hξ]
  rw [massStep_eq_zero _ _ Z h, massStep_eq_zero _ _ _ h, norm_zero,
    zero_pow (by decide : 2 ≠ 0)]

variable [InnerProductSpace ℝ E]

section Integrals

variable [CompleteSpace E]

include hm in
theorem integral_massStep (Z : ℝ → E) :
    ∫ ξ, massStep s m Z ξ = ∑ z ∈ s, m z • Z z := by
  unfold massStep
  rw [integral_finsetSum _ (fun y _ => integrable_massCell s m y (Z y))]
  refine sum_congr rfl fun y hy => ?_
  rw [massCell, integral_indicator measurableSet_Ico, setIntegral_const,
    Real.volume_real_Ico, add_sub_cancel_left, max_eq_left (hm y hy).le]

include hm in
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem integral_massStep_norm_sq (Z : ℝ → E) :
    ∫ ξ, ‖massStep s m Z ξ‖ ^ 2 = ∑ z ∈ s, m z * ‖Z z‖ ^ 2 := by
  simp only [massStep_norm_sq hm Z]
  exact integral_massStep hm (fun z => ‖Z z‖ ^ 2)

include hm in
theorem integral_massStep_Ico (Z : ℝ → E) (a b : ℝ) :
    ∫ ξ in Set.Ico (massStart s m a) (massStart s m b), massStep s m Z ξ =
      ∑ z ∈ s with a ≤ z ∧ z < b, m z • Z z := by
  unfold massStep
  rw [integral_finsetSum _ (fun y _ => (integrable_massCell s m y (Z y)).integrableOn), sum_filter]
  refine sum_congr rfl fun y hy => ?_
  rw [massCell, setIntegral_indicator measurableSet_Ico]
  split
  next h =>
    rw [Set.inter_eq_right.mpr (Set.Ico_subset_Ico (monotone_massStart hm h.1)
      (massStart_add_le hm hy h.2)), setIntegral_const, Real.volume_real_Ico,
      add_sub_cancel_left, max_eq_left (hm y hy).le]
  next h =>
    refine setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ => False.elim (h ⟨?_, ?_⟩)
    · exact le_of_not_gt fun hya => hξ.2.2.not_ge ((massStart_add_le hm hy hya).trans hξ.1.1)
    · exact lt_of_not_ge fun hby => hξ.1.2.not_ge ((monotone_massStart hm hby).trans hξ.2.1)

include hm in
theorem integral_massStep_partial (Z : ℝ → E) (hy : y ∈ s) (hq : q ∈ Set.Icc 0 (m y)) :
    ∫ ξ in Set.Ico (massStart s m y) (massStart s m y + q), massStep s m Z ξ = q • Z y := by
  rw [setIntegral_congr_fun (g := fun _ => Z y) measurableSet_Ico
    (fun ξ hξ => massStep_eq hm Z hy ⟨hξ.1, hξ.2.trans_le (add_le_add_right hq.2 _)⟩),
    setIntegral_const, Real.volume_real_Ico, add_sub_cancel_left, max_eq_left hq.1]

end Integrals

/-! ## Geometry and the two means during a right entry -/

/-- The one-sided average towards the right in mass coordinates. -/
@[expose] noncomputable def avgPlus [CompleteSpace E] (f : ℝ → E) (ξ d : ℝ) : E :=
  d⁻¹ • ∫ η in ξ..ξ + d, f η

/-- The one-sided average towards the left in mass coordinates. -/
@[expose] noncomputable def avgMinus [CompleteSpace E] (f : ℝ → E) (ξ ℓ : ℝ) : E :=
  ℓ⁻¹ • ∫ η in ξ - ℓ..ξ, f η

variable [CompleteSpace E]

theorem avgPlus_eq (f : ℝ → E) (ξ d : ℝ) :
    avgPlus f ξ d = d⁻¹ • ∫ v in (0 : ℝ)..d, f (ξ + v) := by
  rw [avgPlus, intervalIntegral.integral_comp_add_left, add_zero]

theorem avgMinus_eq (f : ℝ → E) (ξ ℓ : ℝ) :
    avgMinus f ξ ℓ = ℓ⁻¹ • ∫ v in (0 : ℝ)..ℓ, f (ξ - v) := by
  rw [avgMinus, intervalIntegral.integral_comp_sub_left, sub_zero]

/-- Left boundary in the original line at a right entry. -/
@[expose] noncomputable def leftCut (x y : ℝ) (u : Bias) : ℝ :=
  x - (u : ℝ) * entryTime x y u

/-- The length `ℓ` is constant throughout the right entry of `y`. -/
@[expose] noncomputable def leftSpan (s : Finset ℝ) (m : ℝ → ℝ) (x y : ℝ) (u : Bias)
    (ξ : ℝ) : ℝ :=
  ξ - massStart s m (leftCut x y u)

/-- Initial right length at the entry of `y`. -/
@[expose] noncomputable def rightBase (s : Finset ℝ) (m : ℝ → ℝ) (y ξ : ℝ) : ℝ :=
  massStart s m y - ξ

theorem leftCut_lt (hxy : x < y) (u : Bias) : leftCut x y u < x :=
  sub_lt_self _ (mul_pos (bias_pos u) (entryTime_pos hxy.ne' u))

theorem preceding_right (hy : y ∈ s) (hxy : x < y)
    (hu : Set.InjOn (fun z => entryTime x z u) s) :
    preceding s x y u = s.filter (fun z => leftCut x y u ≤ z ∧ z < y) := by
  have he : x + (1 - (u : ℝ)) * entryTime x y u = y := by
    rw [entryTime, ite_eq_left hxy,
      mul_div_cancel₀ _ (sub_pos.mpr (bias_lt_one u)).ne', add_sub_cancel]
  refine filter_congr fun z hz => ?_
  have hi := entryTime_le_iff x z u (entryTime_pos hxy.ne' u).le
  rw [he] at hi
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := hi.mp h.le
    exact ⟨hl, hr.lt_of_ne (fun heq => h.ne (heq ▸ rfl))⟩
  · rintro ⟨hl, hr⟩
    exact (hi.mpr ⟨hl, hr.le⟩).lt_of_ne fun heq => hr.ne (hu hz hy heq)

theorem entryMass_right (m : ℝ → ℝ) (hy : y ∈ s) (hxy : x < y)
    (hu : Set.InjOn (fun z => entryTime x z u) s) (ξ q : ℝ) :
    entryMass s m x y u q = rightBase s m y ξ + q + leftSpan s m x y u ξ := by
  rw [entryMass, preceding_right hy hxy hu,
    ← massStart_sub s m ((leftCut_lt hxy u).trans hxy).le, rightBase, leftSpan]
  ring

include hm in
theorem leftSpan_mono {z : ℝ} (hxy : x < y) (hyz : y ≤ z) (u : Bias) (ξ : ℝ) :
    leftSpan s m x y u ξ ≤ leftSpan s m x z u ξ := by
  refine sub_le_sub_left (monotone_massStart hm ?_) _
  unfold leftCut
  rw [entryTime, entryTime, ite_eq_left hxy, ite_eq_left (hxy.trans_le hyz)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_sub_right hyz _) (sub_pos.mpr (bias_lt_one u)).le)
    (bias_pos u).le) _

variable (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
  (hu : Set.InjOn (fun z => entryTime x z u) s)
  (hξ : ξ ∈ Set.Ioo (massStart s m x) (massStart s m x + m x))

include hm hxy hξ in
theorem leftSpan_pos (u : Bias) : 0 < leftSpan s m x y u ξ :=
  sub_pos.mpr ((monotone_massStart hm (leftCut_lt hxy u).le).trans_lt hξ.1)

include hm hx hxy hξ in
theorem rightBase_pos : 0 < rightBase s m y ξ :=
  sub_pos.mpr (hξ.2.trans_le (massStart_add_le hm hx hxy))

include hm hx hy hxy hu hξ in
theorem entryMean_right (Z : ℝ → E) (hq : q ∈ Set.Icc 0 (m y)) :
    entryMean s m Z x y u q =
      ((rightBase s m y ξ + q) / (rightBase s m y ξ + q + leftSpan s m x y u ξ)) •
        avgPlus (massStep s m Z) ξ (rightBase s m y ξ + q) +
      (leftSpan s m x y u ξ / (rightBase s m y ξ + q + leftSpan s m x y u ξ)) •
        avgMinus (massStep s m Z) ξ (leftSpan s m x y u ξ) := by
  let d := rightBase s m y ξ + q
  let ℓ := leftSpan s m x y u ξ
  let f := massStep s m Z
  have hd : 0 < d := add_pos_of_pos_of_nonneg (rightBase_pos hm hx hxy hξ) hq.1
  have hl : 0 < ℓ := leftSpan_pos hm hxy hξ u
  have hL : ξ - ℓ = massStart s m (leftCut x y u) := sub_sub_cancel _ _
  have hR : ξ + d = massStart s m y + q := by unfold d rightBase; ring
  have hI : Integrable f := integrable_massStep s m Z
  have hA := monotone_massStart hm ((leftCut_lt hxy u).trans hxy).le
  have hB := le_add_of_nonneg_right (a := massStart s m y) hq.1
  have he : ((∑ z ∈ preceding s x y u, m z • Z z) + q • Z y) =
      (∫ η in ξ..ξ + d, f η) + ∫ η in ξ - ℓ..ξ, f η := by
    rw [preceding_right hy hxy hu, ← integral_massStep_Ico hm Z,
      ← integral_massStep_partial hm Z hy hq, integral_Ico_eq_integral_Ioc,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hA,
      ← intervalIntegral.integral_of_le hB,
      intervalIntegral.integral_add_adjacent_intervals hI.intervalIntegrable hI.intervalIntegrable,
      add_comm (∫ η in ξ..ξ + d, f η),
      intervalIntegral.integral_add_adjacent_intervals hI.intervalIntegrable hI.intervalIntegrable,
      hL, hR]
  rw [entryMean, he, entryMass_right m hy hxy hu ξ]
  change (d + ℓ)⁻¹ • _ = (d / (d + ℓ)) • avgPlus f ξ d + (ℓ / (d + ℓ)) • avgMinus f ξ ℓ
  rw [avgPlus, avgMinus, smul_add, smul_smul, smul_smul,
    div_eq_inv_mul, div_eq_inv_mul, mul_assoc, mul_assoc, mul_inv_cancel₀ hd.ne',
    mul_inv_cancel₀ hl.ne', mul_one]

/-! ## The two terms in the endpoint integral -/

/-- The value of the mass-coordinate kernel on a single right entry.
Here `t` is the entry time `(y - x)/(1 - u)` and `v` is the field value. -/
@[expose] noncomputable def entryKernel (k : ℝ → ℝ) (θ t ℓ : ℝ) (v : E) (d : ℝ) : E :=
  (k (-log (d + ℓ) - θ * log t) * (d / (d + ℓ))) • v

/-- Integrand in the first endpoint term, equation `l:partone`. -/
@[expose] noncomputable def edgePartOne (f : ℝ → E) (ξ : ℝ) (g : ℝ → E) (d : ℝ) : ℝ :=
  ⟪g d, f (ξ + d) - avgPlus f ξ d⟫_ℝ / d

/-- Integrand in the second endpoint term, equation `l:parttwo`. -/
@[expose] noncomputable def edgePartTwo (f : ℝ → E) (ξ ℓ : ℝ) (g : ℝ → E) (d : ℝ) : ℝ :=
  ℓ / (d + ℓ) * ⟪g d, avgPlus f ξ d - avgMinus f ξ ℓ⟫_ℝ / d

theorem hasDerivAt_avgPlus_sub (f : ℝ → E) (hf : Integrable f) (ξ a : ℝ) {d : ℝ}
    (hd : 0 < d) (hc : ContinuousAt f (ξ + d)) :
    HasDerivAt (fun r => avgPlus f ξ r - avgPlus f ξ a)
      (d⁻¹ • (f (ξ + d) - avgPlus f ξ d)) d := by
  have hp := intervalIntegral.integral_hasDerivAt_right
    (a := ξ) hf.intervalIntegrable hf.aestronglyMeasurable.stronglyMeasurableAtFilter hc
  have hp' : HasDerivAt (fun r => ∫ η in ξ..ξ + r, f η) (f (ξ + d)) d := by
    simpa only [one_smul, Function.comp_def, id_eq] using
      hp.scomp d ((hasDerivAt_id' d).const_add ξ)
  have he := ((hasDerivAt_id' d).fun_inv hd.ne').smul hp'
  rw [show -1 / d ^ 2 = -(d⁻¹ * d⁻¹) by ring, neg_smul, ← smul_smul, ← sub_eq_add_neg,
    ← smul_sub] at he
  exact he.sub_const _

include hm hy in
theorem edgePartOne_eq_inner_deriv (Z : ℝ → E) (ξ a : ℝ) (g : ℝ → E) {d : ℝ}
    (hd : 0 < d) (hy' : ξ + d ∈ Set.Ioo (massStart s m y) (massStart s m y + m y)) :
    edgePartOne (massStep s m Z) ξ g d = ⟪g d,
      deriv (fun r => avgPlus (massStep s m Z) ξ r - avgPlus (massStep s m Z) ξ a) d⟫_ℝ := by
  have hc : ContinuousAt (massStep s m Z) (ξ + d) := by
    refine (continuousAt_const (y := Z y)).congr ?_
    exact (eventually_mem_set.mpr (Ioo_mem_nhds hy'.1 hy'.2)).mono
      fun t ht => (massStep_eq hm Z hy (Set.Ioo_subset_Ico_self ht)).symm
  rw [(hasDerivAt_avgPlus_sub _ (integrable_massStep s m Z) ξ a hd hc).deriv,
    edgePartOne, real_inner_smul_right, div_eq_inv_mul]

omit [CompleteSpace E] in
private theorem edge_split_algebra (v w A B : E) (K : ℝ) {d ℓ : ℝ} (hd : 0 < d) (hl : 0 < ℓ) :
    K / (d + ℓ) * ⟪v, w - ((d / (d + ℓ)) • A + (ℓ / (d + ℓ)) • B)⟫_ℝ =
      ⟪(K * (d / (d + ℓ))) • v, w - A⟫_ℝ / d +
      ℓ / (d + ℓ) * ⟪(K * (d / (d + ℓ))) • v, A - B⟫_ℝ / d := by
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_left]
  have hσ := add_pos hd hl
  field_simp
  ring

include hm hy in
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem massStep_entry (Z : ℝ → E) (ξ : ℝ)
    (hq : q ∈ Set.Ico 0 (m y)) :
    massStep s m Z (ξ + (rightBase s m y ξ + q)) = Z y := by
  rw [rightBase, ← add_assoc, add_sub_cancel]
  exact massStep_eq hm Z hy ⟨le_add_of_nonneg_right hq.1, add_lt_add_right hq.2 _⟩

include hm hx hy hxy hu hξ in
theorem edgeIntegrand_right (k : ℝ → ℝ) (θ : ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E)
    (hq : q ∈ Set.Ico 0 (m y)) :
    let d := rightBase s m y ξ + q
    let ℓ := leftSpan s m x y u ξ
    let g := entryKernel k θ (entryTime x y u) ℓ (Y u x y)
    edgeIntegrand s m k θ Y Z x y u q =
      edgePartOne (massStep s m Z) ξ g d + edgePartTwo (massStep s m Z) ξ ℓ g d := by
  have hd := add_pos_of_pos_of_nonneg (rightBase_pos hm hx hxy hξ) hq.1
  have hl := leftSpan_pos hm hxy hξ u
  have ht := entryTime_pos hxy.ne' u
  dsimp only
  rw [edgeIntegrand, entryMean_right hm hx hy hxy hu hξ Z (Set.Ico_subset_Icc_self hq),
    entryDensity, entryMass_right m hy hxy hu ξ, log_mul (add_pos hd hl).ne'
      (rpow_pos_of_pos ht θ).ne', log_rpow ht, neg_add, ← sub_eq_add_neg,
    edgePartOne, massStep_entry hm hy Z ξ hq, edgePartTwo]
  exact edge_split_algebra _ _ _ _ _ hd hl

private theorem continuousOn_avgPlus (f : ℝ → E) (hf : Integrable f) (ξ : ℝ)
    {r R : ℝ} (hr : 0 < r) : ContinuousOn (avgPlus f ξ) (Set.Icc r R) := by
  have hp := intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) ξ
  exact ((continuousOn_id (s := Set.Icc r R)).inv₀ (fun d hd => (hr.trans_le hd.1).ne')).smul
    (hp.comp (continuous_const.add continuous_id)).continuousOn

omit [CompleteSpace E] in
theorem continuousOn_entryKernel (hk : Continuous k) (θ t : ℝ) (v : E)
    {ℓ r R : ℝ} (hr : 0 < r) (hl : 0 < ℓ) :
    ContinuousOn (entryKernel k θ t ℓ v) (Set.Icc r R) := by
  have hp : ∀ d ∈ Set.Icc r R, d + ℓ ≠ 0 := fun d hd => (add_pos (hr.trans_le hd.1) hl).ne'
  have hc : ContinuousOn (fun d : ℝ => d + ℓ) (Set.Icc r R) :=
    continuousOn_id.add continuousOn_const
  exact ((hk.comp_continuousOn ((hc.log hp).neg.sub continuousOn_const)).mul
    (continuousOn_id.div hc hp)).smul continuousOn_const

/-- The right lengths swept out by the entry of one atom. -/
@[expose] noncomputable def entryBand (s : Finset ℝ) (m : ℝ → ℝ) (y ξ : ℝ) : Set ℝ :=
  Set.Ico (rightBase s m y ξ) (rightBase s m y ξ + m y)

theorem mem_entryBand_iff {d : ℝ} :
    d ∈ entryBand s m y ξ ↔ ξ + d ∈ massCell s m y := by
  simp only [entryBand, massCell, rightBase, Set.mem_Ico]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

include hm in
theorem entryBand_disjoint (hy : y ∈ s) {z : ℝ} (hyz : y < z) (ξ : ℝ) :
    Disjoint (entryBand s m y ξ) (entryBand s m z ξ) := by
  refine Set.disjoint_left.mpr fun d hd hd' => ?_
  exact (mem_entryBand_iff.mp hd).2.not_ge
    ((massStart_add_le hm hy hyz).trans (mem_entryBand_iff.mp hd').1)

include hm hx hy hxy hξ in
theorem integrable_edgeParts (hk : Continuous k) (θ : ℝ) (u : Bias) (v : E) (Z : ℝ → E) :
    let ℓ := leftSpan s m x y u ξ
    let g := entryKernel k θ (entryTime x y u) ℓ v
    IntegrableOn (edgePartOne (massStep s m Z) ξ g) (entryBand s m y ξ) ∧
      IntegrableOn (edgePartTwo (massStep s m Z) ξ ℓ g) (entryBand s m y ξ) := by
  let ℓ := leftSpan s m x y u ξ
  let g := entryKernel k θ (entryTime x y u) ℓ v
  let f := massStep s m Z
  let r := rightBase s m y ξ
  let I := Set.Icc r (r + m y)
  have hr : 0 < r := rightBase_pos hm hx hxy hξ
  have hl : 0 < ℓ := leftSpan_pos hm hxy hξ u
  have hc : ContinuousOn g I := continuousOn_entryKernel hk _ _ v hr hl
  have ha : ContinuousOn (avgPlus f ξ) I :=
    continuousOn_avgPlus f (integrable_massStep s m Z) ξ hr
  have hne : ∀ d ∈ I, d ≠ 0 := fun _ hd => (hr.trans_le hd.1).ne'
  constructor
  · have h1 : ContinuousOn (fun d => ⟪g d, Z y - avgPlus f ξ d⟫_ℝ / d) I :=
      (hc.inner (continuousOn_const.sub ha)).div continuousOn_id hne
    refine (h1.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).congr_fun ?_ measurableSet_Ico
    intro d hd
    rw [edgePartOne, massStep_eq hm Z hy (mem_entryBand_iff.mp hd)]
  · have h2 : ContinuousOn (edgePartTwo f ξ ℓ g) I :=
      ((continuousOn_const.div ((continuousOn_id (s := I)).add continuousOn_const)
        (fun d hd => (add_pos (hr.trans_le hd.1) hl).ne')).mul
        (hc.inner (ha.sub continuousOn_const))).div continuousOn_id hne
    exact h2.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

include hm hy in
theorem integral_entryBand (ξ : ℝ) (F : ℝ → ℝ) :
    (∫ d in entryBand s m y ξ, F d) =
      ∫ q in Set.Ico 0 (m y), F (rightBase s m y ξ + q) := by
  rw [entryBand, integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hm y hy).le, intervalIntegral.integral_comp_add_left,
    add_zero, intervalIntegral.integral_of_le (le_add_of_nonneg_right (hm y hy).le)]

include hm hx hy hxy hu hξ in
theorem integral_edgeIntegrand_right (hk : Continuous k) (θ : ℝ) (Y : Bias → ℝ → ℝ → E)
    (Z : ℝ → E) :
    let ℓ := leftSpan s m x y u ξ
    let g := entryKernel k θ (entryTime x y u) ℓ (Y u x y)
    (∫ q in Set.Ioc 0 (m y), edgeIntegrand s m k θ Y Z x y u q) =
      (∫ d in entryBand s m y ξ, edgePartOne (massStep s m Z) ξ g d) +
        ∫ d in entryBand s m y ξ, edgePartTwo (massStep s m Z) ξ ℓ g d := by
  obtain ⟨hi, hj⟩ := integrable_edgeParts hm hx hy hxy hξ hk θ u (Y u x y) Z
  dsimp only
  rw [← integral_add hi hj, integral_entryBand hm hy, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun q hq =>
    edgeIntegrand_right hm hx hy hxy hu hξ k θ Y Z hq

/-! ## The sum over all right entries and its squared norm -/

/-- The right entries before the cutoff, including the case `T = ⊤`. -/
@[expose] noncomputable def rightEntries (s : Finset ℝ) (x : ℝ) (u : Bias) (T : WithTop ℝ) :
    Finset ℝ :=
  s.filter (fun y => x < y ∧ (entryTime x y u : WithTop ℝ) < T)

/-- The right contribution to the edge average at one fixed asymmetry. -/
@[expose] noncomputable def rightEdge (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (u : Bias) (x : ℝ) : ℝ :=
  ∑ y ∈ rightEntries s x u T,
    ∫ q in Set.Ioc 0 (m y), edgeIntegrand s m k θ Y Z x y u q

/-- The two integrals on each band, summed over all right entries at `x`. -/
@[expose] noncomputable def rightEdgeAtMass (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (u : Bias) (x ξ : ℝ) : ℝ :=
  ∑ y ∈ rightEntries s x u T,
    let ℓ := leftSpan s m x y u ξ
    let g := entryKernel k θ (entryTime x y u) ℓ (Y u x y)
    (∫ d in entryBand s m y ξ, edgePartOne (massStep s m Z) ξ g d) +
      ∫ d in entryBand s m y ξ, edgePartTwo (massStep s m Z) ξ ℓ g d

/-- The sum in mass coordinates, taken to vanish outside the cell interiors. -/
@[expose] noncomputable def rightEdgeMassForm (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (u : Bias) (ξ : ℝ) : ℝ :=
  ∑ x ∈ s, (Set.Ioo (massStart s m x) (massStart s m x + m x)).indicator
    (rightEdgeAtMass s m k θ T Y Z u x) ξ

include hm hx hu hξ in
theorem rightEdgeAtMass_eq (hk : Continuous k) (θ : ℝ) (T : WithTop ℝ)
    (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) :
    rightEdgeAtMass s m k θ T Y Z u x ξ = rightEdge s m k θ T Y Z u x := by
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hy, hxy, _⟩ := mem_filter.mp hy
  exact (integral_edgeIntegrand_right hm hx hy hxy hu hξ hk θ Y Z).symm

include hm in
theorem rightEdgeMassForm_ae_eq (hk : Continuous k) (θ : ℝ) (T : WithTop ℝ)
    (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E)
    (hu : ∀ x ∈ s, Set.InjOn (fun y => entryTime x y u) s) :
    rightEdgeMassForm s m k θ T Y Z u =ᵐ[volume]
      massStep s m (rightEdge s m k θ T Y Z u) := by
  have ha : ∀ᵐ ξ ∂volume, ξ ∉ (s.image (massStart s m) : Finset ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    exact (s.image (massStart s m)).finite_toSet.measure_zero (volume : Measure ℝ)
  filter_upwards [ha] with ξ hξ
  refine sum_congr rfl fun x hx => ?_
  by_cases h : ξ ∈ massCell s m x
  · have hi : ξ ∈ Set.Ioo (massStart s m x) (massStart s m x + m x) :=
      ⟨h.1.lt_of_ne (fun he => hξ (mem_image.mpr ⟨x, hx, he⟩)), h.2⟩
    rw [Set.indicator_of_mem hi, Set.indicator_of_mem h]
    exact rightEdgeAtMass_eq hm hx (hu x hx) hi hk θ T Y Z
  · rw [Set.indicator_of_notMem (fun hi => h (Set.Ioo_subset_Ico_self hi)),
      Set.indicator_of_notMem h]

include hm in
theorem rightEdgeMassForm_norm_sq (hk : Continuous k) (θ : ℝ) (T : WithTop ℝ)
    (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E)
    (hu : ∀ x ∈ s, Set.InjOn (fun y => entryTime x y u) s) :
    Integrable (fun ξ => ‖rightEdgeMassForm s m k θ T Y Z u ξ‖ ^ 2) ∧
    (∫ ξ, ‖rightEdgeMassForm s m k θ T Y Z u ξ‖ ^ 2) =
      ∑ x ∈ s, m x * ‖rightEdge s m k θ T Y Z u x‖ ^ 2 := by
  let W := rightEdge s m k θ T Y Z u
  have h : (fun ξ => ‖rightEdgeMassForm s m k θ T Y Z u ξ‖ ^ 2) =ᵐ[volume]
      massStep s m (fun x => ‖W x‖ ^ 2) := by
    filter_upwards [rightEdgeMassForm_ae_eq hm hk θ T Y Z hu] with ξ hξ
    exact (congrArg (fun r : ℝ => ‖r‖ ^ 2) hξ).trans (massStep_norm_sq hm W ξ)
  exact ⟨(integrable_massStep _ _ _).congr h.symm,
    (integral_congr_ae h).trans (integral_massStep hm _)⟩

theorem ae_all_entries (s : Finset ℝ) {T : WithTop ℝ} (hT : 0 < T) :
    ∀ᵐ u ∂biasMeasure, ∀ x ∈ s, Set.InjOn (fun y => entryTime x y u) s := by
  exact (ae_ball_iff s.countable_toSet).mpr fun x _ =>
    (ae_good_entries s x hT).mono fun _ h => h.1

/-! ## Reflection of the left entries -/

/-- Reflection sends the bias to its complement. -/
@[expose] noncomputable def reflectBias (u : Bias) : Bias :=
  ⟨1 - (u : ℝ), by
    constructor
    · linarith only [u.property.2]
    · linarith only [u.property.1]⟩

@[simp] theorem reflectBias_reflectBias (u : Bias) : reflectBias (reflectBias u) = u :=
  Subtype.ext (sub_sub_cancel _ _)

@[simp] theorem entryTime_reflect (x y : ℝ) (u : Bias) :
    entryTime (-x) (-y) (reflectBias u) = entryTime x y u := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [entryTime, entryTime, ite_eq_right (not_lt.mpr (neg_le_neg h.le)),
      ite_eq_left h, neg_sub_neg]
    rfl
  · rw [entryTime_self, entryTime_self]
  · rw [entryTime, entryTime, ite_eq_left (neg_lt_neg h),
      ite_eq_right (not_lt.mpr h.le), neg_sub_neg]
    simp only [reflectBias, sub_sub_cancel]

theorem preceding_reflect (s : Finset ℝ) (x y : ℝ) (u : Bias) :
    preceding (s.image Neg.neg) (-x) (-y) (reflectBias u) =
      (preceding s x y u).image Neg.neg := by
  simp only [preceding, filter_image, entryTime_reflect]

theorem injOn_entries_reflect (hu : Set.InjOn (fun y => entryTime x y u) s) :
    Set.InjOn (fun y => entryTime (-x) y (reflectBias u)) (s.image Neg.neg) := by
  intro a ha b hb he
  obtain ⟨a, has, rfl⟩ := mem_image.mp ha
  obtain ⟨b, hbs, rfl⟩ := mem_image.mp hb
  simp only [entryTime_reflect] at he
  exact congrArg Neg.neg (hu has hbs he)

/-- Reflection of both spatial arguments and of the bias-dependent field. -/
@[expose] noncomputable def reflectField (Y : Bias → ℝ → ℝ → E) (u : Bias) (x y : ℝ) : E :=
  Y (reflectBias u) (-x) (-y)

omit [CompleteSpace E] in
theorem edgeIntegrand_reflect (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (x y : ℝ) (u : Bias) (q : ℝ) :
    edgeIntegrand (s.image Neg.neg) (fun z => m (-z)) k θ (reflectField Y)
      (fun z => Z (-z)) (-x) (-y) (reflectBias u) q =
      edgeIntegrand s m k θ Y Z x y u q := by
  simp only [edgeIntegrand, entryDensity, entryMean, entryMass, preceding_reflect,
    entryTime_reflect, reflectField, reflectBias_reflectBias, sum_image neg_injective.injOn, neg_neg]

omit [CompleteSpace E] in
theorem edge_sum_eq_right_add_reflected (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (x : ℝ) (u : Bias) :
    (∑ y ∈ s with y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T,
      ∫ q in Set.Ioc 0 (m y), edgeIntegrand s m k θ Y Z x y u q) =
      rightEdge s m k θ T Y Z u x +
        rightEdge (s.image Neg.neg) (fun z => m (-z)) k θ T
          (reflectField Y) (fun z => Z (-z)) (reflectBias u) (-x) := by
  simp only [rightEdge, rightEntries, filter_image, neg_lt_neg_iff, entryTime_reflect,
    sum_image neg_injective.injOn, neg_neg, edgeIntegrand_reflect]
  rw [← sum_filter_add_sum_filter_not _ (fun y => x < y)]
  simp only [filter_filter]
  congr 1
  · refine sum_congr (filter_congr fun y _ => ?_) (fun _ _ => rfl)
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.ne', h.2⟩, h.1⟩⟩
  · refine sum_congr (filter_congr fun y _ => ?_) (fun _ _ => rfl)
    exact ⟨fun h => ⟨(le_of_not_gt h.2).lt_of_ne h.1.1, h.1.2⟩,
      fun h => ⟨⟨h.1.ne, h.2⟩, h.1.not_gt⟩⟩

variable {L J : ℝ} {Y : Bias → ℝ → ℝ → E}

include hm hx in
/-- For the actual edge operator, the sum of the two mass-coordinate expressions is
integrable in the bias and recover the original average. -/
theorem edgeAverage_mass_decomposition (θ : ℝ) {T : WithTop ℝ} (hT : 0 < T)
    (hk : Continuous k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ v, 0 ≤ k v)
    (Z : ℝ → E) (hYm : ∀ y ∈ s, y ≠ x → StronglyMeasurable (fun u => Y u x y))
    (hY : ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ 1) :
    let F := fun u =>
      rightEdgeAtMass s m k θ T Y Z u x (massStart s m x + m x / 2) +
      rightEdgeAtMass (s.image Neg.neg) (fun z => m (-z)) k θ T
        (reflectField Y) (fun z => Z (-z)) (reflectBias u) (-x)
        (massStart (s.image Neg.neg) (fun z => m (-z)) (-x) + m x / 2)
    Integrable F biasMeasure ∧ edgeAverage s m k θ T Y Z x = ∫ u, F u ∂biasMeasure := by
  intro F
  have he : (fun u => ∑ y ∈ s with y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T,
      ∫ q in Set.Ioc 0 (m y), edgeIntegrand s m k θ Y Z x y u q) =ᵐ[biasMeasure] F := by
    have hm' : ∀ z ∈ s.image Neg.neg, 0 < m (-z) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      rw [neg_neg]
      exact hm y hy
    have hξ' (r : ℝ) : r + m x / 2 ∈ Set.Ioo r (r + m x) := by
      constructor <;> linarith only [hm x hx]
    have hξr : ∀ r : ℝ, r + m x / 2 ∈ Set.Ioo r (r + m (- -x)) := by
      rw [neg_neg]
      exact hξ'
    filter_upwards [ae_good_entries s x hT] with u hu
    unfold F
    rw [edge_sum_eq_right_add_reflected,
      rightEdgeAtMass_eq hm hx hu.1 (hξ' _) hk,
      rightEdgeAtMass_eq hm' (mem_image_of_mem Neg.neg hx)
        (injOn_entries_reflect hu.1) (hξr _) hk]
  exact ⟨(integrable_edgeAverage_sum hm hx θ T hk hs hp Z hYm hY).congr he,
    integral_congr_ae he⟩

end RemovableSingularityLean.OrderedLine
