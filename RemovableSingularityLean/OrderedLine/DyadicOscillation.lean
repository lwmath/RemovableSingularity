/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.EdgeWeights
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic oscillations of the one-sided averages

Appendix. The oscillation is the diameter
of the union of the two images of a closed dyadic interval. Shared
endpoints give a telescoping bound across scales. We absorb the length
of this chain in a geometric weight before summing over the entries.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : ℝ → E} {ξ d ℓ : ℝ} {a b i j : ℤ}

/-- The closed interval of lengths at scale `j`. -/
@[expose] noncomputable def dyadic (j : ℤ) : Set ℝ :=
  Set.Icc (2 ^ j) (2 ^ (j + 1))

theorem dyadic_pos (hd : d ∈ dyadic j) : 0 < d :=
  (zpow_pos (by norm_num : (0 : ℝ) < 2) j).trans_le hd.1

theorem dyadic_endpoints (j : ℤ) :
    (2 : ℝ) ^ j ∈ dyadic j ∧ (2 : ℝ) ^ (j + 1) ∈ dyadic j := by
  have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show j ≤ j + 1 by omega)
  exact ⟨⟨le_rfl, h⟩, ⟨h, le_rfl⟩⟩

/-- All positive- and negative-direction averages at this scale. -/
@[expose] noncomputable def dyadicValues (f : ℝ → E) (ξ : ℝ) (j : ℤ) : Set E :=
  avgPlus f ξ '' dyadic j ∪ avgMinus f ξ '' dyadic j

/-- The oscillation `ω_j(f)(ξ)` from the manuscript. -/
@[expose] noncomputable def dyadicOsc (f : ℝ → E) (ξ : ℝ) (j : ℤ) : ℝ :=
  Metric.diam (dyadicValues f ξ j)

theorem isCompact_dyadicValues (hf : ∀ a b, IntervalIntegrable f volume a b) (ξ : ℝ) (j : ℤ) :
    IsCompact (dyadicValues f ξ j) := by
  have hp := intervalIntegral.continuous_primitive hf ξ
  have hi : ContinuousOn (fun d => d⁻¹) (dyadic j) :=
    (continuousOn_id (s := dyadic j)).inv₀ (fun _ hd => (dyadic_pos hd).ne')
  have ha : ContinuousOn (avgPlus f ξ) (dyadic j) :=
    hi.smul (hp.comp (continuous_const.add continuous_id)).continuousOn
  have hb : ContinuousOn (avgMinus f ξ) (dyadic j) := by
    refine (hi.smul (hp.comp ((continuous_const (y := ξ)).sub continuous_id)).neg.continuousOn).congr ?_
    intro d _
    change d⁻¹ • (∫ η in ξ - d..ξ, f η) = d⁻¹ • -(∫ η in ξ..ξ - d, f η)
    rw [intervalIntegral.integral_symm]
  exact (isCompact_Icc.image_of_continuousOn ha).union
    (isCompact_Icc.image_of_continuousOn hb)

theorem norm_sub_le_dyadicOsc (hf : ∀ a b, IntervalIntegrable f volume a b)
    {A B : E} (hA : A ∈ dyadicValues f ξ j) (hB : B ∈ dyadicValues f ξ j) :
    ‖A - B‖ ≤ dyadicOsc f ξ j := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (isCompact_dyadicValues hf ξ j).isBounded hA hB

private theorem dyadic_chain (hf : ∀ a b, IntervalIntegrable f volume a b)
    {A : E} (hA : A ∈ dyadicValues f ξ j) (n : ℕ) {B : E}
    (hB : B ∈ dyadicValues f ξ (j + n)) :
    ‖A - B‖ ≤ ∑ i ∈ Icc j (j + n), dyadicOsc f ξ i := by
  induction n generalizing B with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Icc_self, sum_singleton] at hB ⊢
    exact norm_sub_le_dyadicOsc hf hA hB
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc] at hB ⊢
    let P := avgPlus f ξ (2 ^ (j + n + 1))
    have hP : P ∈ dyadicValues f ξ (j + n) :=
      Or.inl ⟨_, (dyadic_endpoints _).2, rfl⟩
    have hP' : P ∈ dyadicValues f ξ (j + n + 1) :=
      Or.inl ⟨_, (dyadic_endpoints _).1, rfl⟩
    have he : Icc j (j + n + 1) = insert (j + n + 1) (Icc j (j + n)) := by
      ext k
      simp only [mem_insert, mem_Icc]
      omega
    rw [he, sum_insert (by simp only [mem_Icc]; omega), add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub A P B).trans
      (add_le_add (ih hP) (norm_sub_le_dyadicOsc hf hP' hB))

/-- The shared-endpoint comparison for any two choices of signs and
lengths. Only the intervening scales occur in this bound. -/
theorem dyadic_chain_sq (hf : ∀ a b, IntervalIntegrable f volume a b)
    {A B : E} (hA : A ∈ dyadicValues f ξ j) (hB : B ∈ dyadicValues f ξ i) (hji : j ≤ i) :
    ‖A - B‖ ^ 2 ≤ ((i - j).natAbs + 1 : ℝ) * ∑ r ∈ Icc j i, dyadicOsc f ξ r ^ 2 := by
  have he : j + ((i - j).natAbs : ℤ) = i := by omega
  have h : ‖A - B‖ ≤ ∑ r ∈ Icc j i, dyadicOsc f ξ r := by
    have hp := dyadic_chain hf hA (i - j).natAbs (B := B) (by rwa [he])
    rwa [he] at hp
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have hcard : (i + 1 - j).toNat = (i - j).natAbs + 1 := by omega
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, Int.card_Icc,
    hcard, Nat.cast_add, Nat.cast_one] using
    sum_mul_sq_le_sq_mul_sq (Icc j i) (fun _ => (1 : ℝ)) (dyadicOsc f ξ)

/-- Decay of the coefficient at separated scales. -/
theorem dyadic_fraction_le (hd : d ∈ dyadic j) (hl : ℓ ∈ dyadic i) :
    d * ℓ ^ 2 / (d + ℓ) ^ 3 ≤ 2 / (2 : ℝ) ^ (i - j).natAbs := by
  have hd' := dyadic_pos hd
  have hl' := dyadic_pos hl
  have hσ := add_pos hd' hl'
  have hr {u v : ℝ} {a b : ℤ} (hu : u ∈ dyadic a) (hv : v ∈ dyadic b) (hab : a ≤ b) :
      u / v ≤ 2 / (2 : ℝ) ^ (b - a).natAbs := by
    apply (div_le_div₀ (by positivity) hu.2 (zpow_pos (by norm_num) _) hv.1).trans
    have he : b = a + ((b - a).natAbs : ℤ) := by omega
    conv_lhs => rhs; rw [he]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    exact le_of_eq (mul_div_mul_left _ _ (by positivity))
  rcases le_total j i with h | h
  · refine le_trans ?_ (hr hd hl h)
    rw [div_le_div_iff₀ (pow_pos hσ _) hl']
    rw [mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl'.le (le_add_of_nonneg_left hd'.le) _)
      hd'.le
  · rw [show (i - j).natAbs = (j - i).natAbs by omega]
    refine le_trans ?_ (hr hl hd h)
    rw [div_le_div_iff₀ (pow_pos hσ _) hd']
    calc
      _ = ℓ * (d ^ 2 * ℓ) := by ring
      _ ≤ ℓ * ((d + ℓ) ^ 2 * (d + ℓ)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ hd'.le (le_add_of_nonneg_right hl'.le) _)
            (le_add_of_nonneg_left hd'.le) hl'.le (sq_nonneg _)) hl'.le
      _ = _ := by ring

private theorem chain_factor (n : ℕ) :
    2 / (2 : ℝ) ^ n * ((n : ℝ) + 1) ≤ 4 * (3 / 4 : ℝ) ^ n := by
  have h : (n : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ n := by
    have h' := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) n
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h'
    linarith only [h']
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / (2 : ℝ) ^ n)).trans_eq ?_
  have he : (3 / 4 : ℝ) ^ n = (3 / 2 : ℝ) ^ n / 2 ^ n := by
    rw [← div_pow, show (3 / 2 / 2 : ℝ) = 3 / 4 by norm_num]
  rw [he]
  ring

/-- Geometrically weighted sum over a finite set of scales. -/
@[expose] noncomputable def dyadicSum (f : ℝ → E) (ξ : ℝ) (I : Finset ℤ) (j : ℤ) : ℝ :=
  ∑ r ∈ I, (3 / 4 : ℝ) ^ (r - j).natAbs * dyadicOsc f ξ r ^ 2

theorem dyadicSum_nonneg (f : ℝ → E) (ξ : ℝ) (I : Finset ℤ) (j : ℤ) :
    0 ≤ dyadicSum f ξ I j :=
  sum_nonneg fun _ _ => by positivity

/-- Bound the integrand of the second endpoint term on the entire
`j`-th dyadic interval, uniformly in the length on the other side. -/
theorem edgeOscillation_le_dyadicSum (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hj : j ∈ Icc a b) (hi : i ∈ Icc a b) (hd : d ∈ dyadic j) (hl : ℓ ∈ dyadic i)
    (ξ : ℝ) :
    edgeOscillation f ξ ℓ d ≤ 4 * dyadicSum f ξ (Icc a b) j / (2 : ℝ) ^ j := by
  let R := Icc (min i j) (max i j)
  have hA : avgPlus f ξ d ∈ dyadicValues f ξ j := Or.inl ⟨_, hd, rfl⟩
  have hB : avgMinus f ξ ℓ ∈ dyadicValues f ξ i := Or.inr ⟨_, hl, rfl⟩
  have hchain : ‖avgPlus f ξ d - avgMinus f ξ ℓ‖ ^ 2 ≤
      ((i - j).natAbs + 1 : ℝ) * ∑ r ∈ R, dyadicOsc f ξ r ^ 2 := by
    unfold R
    rcases le_total j i with h | h
    · rw [min_eq_right h, max_eq_left h]
      exact dyadic_chain_sq hf hA hB h
    · rw [min_eq_left h, max_eq_right h, norm_sub_rev,
        show (i - j).natAbs = (j - i).natAbs by omega]
      exact dyadic_chain_sq hf hB hA h
  have hsub : R ⊆ Icc a b := by
    exact Icc_subset_Icc (le_min (mem_Icc.mp hi).1 (mem_Icc.mp hj).1)
      (max_le (mem_Icc.mp hi).2 (mem_Icc.mp hj).2)
  have hnn : 0 ≤ edgeOscillation f ξ ℓ d := by
    unfold edgeOscillation
    have := dyadic_pos hd
    have := dyadic_pos hl
    positivity
  rw [le_div_iff₀' (by positivity : 0 < (2 : ℝ) ^ j)]
  refine (mul_le_mul_of_nonneg_right hd.1 hnn).trans ?_
  rw [edgeOscillation, ← mul_assoc, ← mul_div_assoc]
  refine (mul_le_mul (dyadic_fraction_le hd hl) hchain (sq_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (chain_factor _)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun r => (3 / 4 : ℝ) ^ (r - j).natAbs * dyadicOsc f ξ r ^ 2)
    (fun _ _ _ => by positivity))
  intro r hr
  have hh := mem_Icc.mp hr
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (sq_nonneg _)

private theorem sum_geometric_nat (I : Finset ℕ) :
    (∑ n ∈ I, (3 / 4 : ℝ) ^ n) ≤ 4 := by
  have hsub : I ⊆ range (I.sup id + 1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  have h := geom_sum_mul (3 / 4 : ℝ) (I.sup id + 1)
  linarith only [h, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (I.sup id + 1)]

theorem sum_dyadicSum_le (f : ℝ → E) (ξ : ℝ) (I : Finset ℤ) :
    (∑ j ∈ I, dyadicSum f ξ I j) ≤ 8 * ∑ i ∈ I, dyadicOsc f ξ i ^ 2 := by
  unfold dyadicSum
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  let r := fun j : ℤ => (i - j).natAbs
  have hs (S : Finset ℤ) (h : Set.InjOn r S) : (∑ j ∈ S, (3 / 4 : ℝ) ^ r j) ≤ 4 := by
    have he := sum_geometric_nat (S.image r)
    rwa [sum_image h] at he
  rw [← sum_filter_add_sum_filter_not _ (fun j => j ≤ i)]
  refine (add_le_add (hs _ ?_) (hs _ ?_)).trans (by norm_num)
  · intro j hj k hk he
    have hj' := (mem_filter.mp hj).2
    have hk' := (mem_filter.mp hk).2
    unfold r at he
    omega
  · intro j hj k hk he
    have hj' := (mem_filter.mp hj).2
    have hk' := (mem_filter.mp hk).2
    unfold r at he
    omega

/-! ## Summing the integrals on the disjoint entry bands -/

private noncomputable def dyadicMajorant (f : ℝ → E) (ξ : ℝ) (I : Finset ℤ) (d : ℝ) : ℝ :=
  ∑ j ∈ I, (dyadic j).indicator (fun _ => 4 * dyadicSum f ξ I j / (2 : ℝ) ^ j) d

private theorem dyadicMajorant_nonneg (f : ℝ → E) (ξ : ℝ) (I : Finset ℤ) (d : ℝ) :
    0 ≤ dyadicMajorant f ξ I d := by
  refine sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => ?_) _
  exact div_nonneg (mul_nonneg (by norm_num) (dyadicSum_nonneg _ _ _ _)) (by positivity)

private theorem integral_dyadicMajorant_le (f : ℝ → E) (ξ : ℝ) (I : Finset ℤ) :
    Integrable (dyadicMajorant f ξ I) ∧
    (∫ d, dyadicMajorant f ξ I d) ≤ 32 * ∑ i ∈ I, dyadicOsc f ξ i ^ 2 := by
  have hi (j : ℤ) (_ : j ∈ I) :
      Integrable ((dyadic j).indicator (fun _ => 4 * dyadicSum f ξ I j / (2 : ℝ) ^ j)) := by
    exact (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  refine ⟨integrable_finsetSum I hi, ?_⟩
  have he : (∫ d, dyadicMajorant f ξ I d) = 4 * ∑ j ∈ I, dyadicSum f ξ I j := by
    unfold dyadicMajorant
    rw [integral_finsetSum I hi, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    rw [dyadic, integral_indicator measurableSet_Icc, setIntegral_const, volume_real_Icc,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
      show (2 : ℝ) ^ j * 2 - 2 ^ j = 2 ^ j by ring, max_eq_left hp.le, smul_eq_mul,
      mul_div_cancel₀ _ hp.ne']
  linarith only [he, sum_dyadicSum_le f ξ I]

private theorem dyadic_cover {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ a b : ℤ, ∀ d ∈ Set.Icc r R, ∃ j ∈ Icc a b, d ∈ dyadic j := by
  obtain ⟨a, ha⟩ := exists_mem_Ico_zpow hr (by norm_num : (1 : ℝ) < 2)
  obtain ⟨b, hb⟩ := exists_mem_Ico_zpow hR (by norm_num : (1 : ℝ) < 2)
  refine ⟨a, b, fun d hd => ?_⟩
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (hr.trans_le hd.1) (by norm_num : (1 : ℝ) < 2)
  have he := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    ((ha.1.trans hd.1).trans_lt hj.2)
  have he' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    ((hj.1.trans hd.2).trans_lt hb.2)
  exact ⟨j, mem_Icc.mpr ⟨by omega, by omega⟩, Set.Ico_subset_Icc_self hj⟩

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y : ℝ} {u : Bias}
variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s)
  (hξ : ξ ∈ Set.Ioo (massStart s m x) (massStart s m x + m x))

include hm hx hξ in
private theorem cover_right_lengths (u : Bias) :
    ∃ a b : ℤ, ∀ y ∈ s, x < y → ∀ d ∈ entryBand s m y ξ,
      (∃ j ∈ Icc a b, d ∈ dyadic j) ∧ (∃ i ∈ Icc a b, leftSpan s m x y u ξ ∈ dyadic i) := by
  let r := min (ξ - massStart s m x) (massStart s m x + m x - ξ)
  have hr : 0 < r := lt_min (sub_pos.mpr hξ.1) (sub_pos.mpr hξ.2)
  have hR : 0 < ∑ z ∈ s, m z := sum_pos hm ⟨_, hx⟩
  obtain ⟨a, b, hcover⟩ := dyadic_cover hr hR
  have h0 (t : ℝ) : 0 ≤ massStart s m t :=
    sum_nonneg fun z hz => (hm z (mem_filter.mp hz).1).le
  have h1 (z : ℝ) (hz : z ∈ s) : massStart s m z + m z ≤ ∑ t ∈ s, m t := by
    refine (massStart_add_le hm hz (lt_add_one z)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t ht _ => (hm t ht).le
  refine ⟨a, b, fun y hy hxy d hd => ⟨hcover d ?_, hcover _ ?_⟩⟩
  · have hd' := mem_entryBand_iff.mp hd
    exact ⟨(min_le_right _ _).trans (sub_le_iff_le_add'.mpr
      ((massStart_add_le hm hx hxy).trans hd'.1)),
      (le_add_of_nonneg_left ((h0 x).trans hξ.1.le)).trans
        (hd'.2.le.trans (h1 y hy))⟩
  · exact ⟨(min_le_left _ _).trans
      (sub_le_sub_left (monotone_massStart hm (leftCut_lt hxy u).le) _),
      (sub_le_self ξ (h0 _)).trans (hξ.2.le.trans (h1 x hx))⟩

include hm hx hξ in
/-- The full oscillation integral for every right entry at this mass
coordinate is bounded by a finite square sum, with a universal constant.
The scale interval is independent of the field and the cutoff. -/
theorem sum_edgeOscillation_le (u : Bias) :
    ∃ a b : ℤ, ∀ (T : WithTop ℝ) (Z : ℝ → E),
      (∑ y ∈ rightEntries s x u T, ∫ d in entryBand s m y ξ,
        edgeOscillation (massStep s m Z) ξ (leftSpan s m x y u ξ) d) ≤
          32 * ∑ i ∈ Icc a b, dyadicOsc (massStep s m Z) ξ i ^ 2 := by
  obtain ⟨a, b, hcover⟩ := cover_right_lengths hm hx hξ u
  refine ⟨a, b, fun T Z => ?_⟩
  let B := fun y => entryBand s m y ξ
  let f := massStep s m Z
  let G := dyadicMajorant f ξ (Icc a b)
  have hf := integrable_massStep s m Z
  obtain ⟨hi, hbound⟩ := integral_dyadicMajorant_le f ξ (Icc a b)
  have hd : (rightEntries s x u T : Set ℝ).PairwiseDisjoint B := by
    intro y hy z hz hne
    rcases hne.lt_or_gt with h | h
    · exact entryBand_disjoint hm (mem_filter.mp hy).1 h ξ
    · exact (entryBand_disjoint hm (mem_filter.mp hz).1 h ξ).symm
  calc
    _ ≤ ∑ y ∈ rightEntries s x u T, ∫ d in B y, G d := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨hy, hxy, _⟩ := mem_filter.mp hy
      have hr := rightBase_pos hm hx hxy hξ
      have hl := leftSpan_pos hm hxy hξ u
      refine setIntegral_mono_on (integrable_edgeOscillation Z hr hl) hi.integrableOn
        measurableSet_Ico fun d h => ?_
      obtain ⟨⟨j, hj, hd⟩, i, hi, hℓ⟩ := hcover y hy hxy d h
      refine (edgeOscillation_le_dyadicSum (fun _ _ => hf.intervalIntegrable) hj hi hd hℓ ξ).trans ?_
      unfold G dyadicMajorant
      refine le_trans ?_ (single_le_sum (f := fun r => (dyadic r).indicator
        (fun _ => 4 * dyadicSum f ξ (Icc a b) r / (2 : ℝ) ^ r) d) ?_ hj)
      · rw [Set.indicator_of_mem hd]
      · exact fun r _ => Set.indicator_nonneg (fun _ _ =>
          div_nonneg (mul_nonneg (by norm_num) (dyadicSum_nonneg _ _ _ _)) (by positivity)) _
    _ ≤ _ := by
      rw [← integral_biUnion_finset (s := B) (f := G) _ (fun _ _ => measurableSet_Ico) hd (fun _ _ => hi.integrableOn)]
      exact (setIntegral_le_integral hi
        (Filter.Eventually.of_forall (dyadicMajorant_nonneg _ _ _))).trans hbound

/-- The second right-entry contribution at a point in the mass cell of
`x`, given by the sum of the second integrals in `rightEdgeAtMass`. -/
@[expose] noncomputable def rightPartTwo (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (u : Bias) (x ξ : ℝ) : ℝ :=
  ∑ y ∈ rightEntries s x u T,
    let ℓ := leftSpan s m x y u ξ
    let g := entryKernel k θ (entryTime x y u) ℓ (Y u x y)
    ∫ d in entryBand s m y ξ, edgePartTwo (massStep s m Z) ξ ℓ g d

variable {L J θ C : ℝ}

include hm hx hξ in
/-- Pointwise estimate in terms of actual dyadic oscillations, before
the application of `l:osc`. No summability hypothesis is needed. -/
theorem rightPartTwo_sq_le (hu : Set.InjOn (fun z => entryTime x z u) s)
    (T : WithTop ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ z, 0 ≤ k z)
    (hone : ∫ t, k t = 1) (hθ : 0 < θ) (hK : ∀ z, k z ≤ C / J)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1) (Z : ℝ → E) :
    ∃ a b : ℤ, rightPartTwo s m k θ T Y Z u x ξ ^ 2 ≤
      (C / J * 32) * ∑ i ∈ Icc a b, dyadicOsc (massStep s m Z) ξ i ^ 2 := by
  obtain ⟨a, b, hsum⟩ := sum_edgeOscillation_le (E := E) hm hx hξ u
  refine ⟨a, b, ?_⟩
  rw [mul_assoc]
  exact (sum_edgePartTwo_sq_le hm hx hu hξ T hk hs hp hone hθ hK Y hY Z).trans
    (mul_le_mul_of_nonneg_left (hsum T Z) ((hp 0).trans (hK 0)))

end RemovableSingularityLean.OrderedLine
