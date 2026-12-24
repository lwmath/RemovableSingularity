/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.DyadicOscillation
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variation of the endpoint kernel

Appendix. The kernel is extended by zero off the union
of the right-entry intervals. Its variation includes both terminal jumps.
-/

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y z ξ d d' ℓ ℓ' t t' θ L J K C : ℝ}
  {u : Bias} {T : WithTop ℝ}

private theorem fraction_log_bound (hd : 0 < d) (hd' : d ≤ d') (hl : 0 < ℓ) (hl' : ℓ ≤ ℓ') :
    |d / (d + ℓ) - d' / (d' + ℓ')| ≤ log (d' + ℓ') - log (d + ℓ) := by
  have ha := add_pos hd hl
  have hb := add_pos (hd.trans_le hd') (hl.trans_le hl')
  have hc := add_le_add hd' hl'
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  refine le_trans ?_ (show 1 - (d + ℓ) / (d' + ℓ') ≤ _ by linarith only [h])
  rw [abs_sub_le_iff]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hc) hl.le
    have h₂ := mul_le_mul_of_nonneg_right hd' ha.le
    field_simp
    linarith only [h₁, h₂]
  · have h₁ := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hc) hd.le
    have h₂ := mul_le_mul_of_nonneg_right hl' ha.le
    field_simp
    linarith only [h₁, h₂]

private theorem scaled_sub_le {A B : E} (hB : ‖B‖ ≤ 1) {r r' : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖r • A - r' • B‖ ≤ ‖A - B‖ + |r - r'| := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (r • B) _).trans ?_
  rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hr')
    (mul_le_of_le_one_right (abs_nonneg _) hB)

private theorem kernel_product_bound {A B : E} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hK : k₁ ≤ K)
    {D : ℝ} (hD : 0 ≤ D) (h : k₁ ≠ 0 → k₂ ≠ 0 → ‖A - B‖ ≤ D) :
    ‖k₁ • A - k₂ • B‖ ≤ ‖k₁ - k₂‖ + K * D := by
  have hle : ‖k₁ - k₂‖ ≤ ‖k₁ - k₂‖ + K * D :=
    le_add_of_nonneg_right (mul_nonneg (hk₁.trans hK) hD)
  by_cases h₁ : k₁ = 0
  · refine le_trans ?_ hle
    rw [h₁, zero_smul, zero_sub, zero_sub, norm_neg, norm_neg, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hB
  by_cases h₂ : k₂ = 0
  · refine le_trans ?_ hle
    rw [h₂, zero_smul, sub_zero, sub_zero, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hA
  refine (norm_sub_le_norm_sub_add_norm_sub _ (k₁ • B) _).trans ?_
  rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, Real.norm_of_nonneg hk₁, add_comm]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hB)
    (mul_le_mul hK (h h₁ h₂) (norm_nonneg _) (hk₁.trans hK))

private noncomputable def clipped (L J v : ℝ) : ℝ :=
  max (L - J) (min v (L + J))

private theorem clipped_eq {v : ℝ} (h : v ∈ Set.Icc (L - J) (L + J)) :
    clipped L J v = v := by
  rw [clipped, min_eq_left h.2, max_eq_right h.1]

private noncomputable def kernelControl (k : ℝ → ℝ) (L J K C θ v : ℝ) : ℝ :=
  (∫ t in Set.Ioi v, ‖deriv k t‖) + K * ((1 + C / θ) * (L + J - clipped L J v))

private theorem kernelControl_bounds (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hder : (∫ t, ‖deriv k t‖) ≤ K) (hK : 0 ≤ K) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hJ : 0 ≤ J) (v : ℝ) :
    0 ≤ kernelControl k L J K C θ v ∧
      kernelControl k L J K C θ v ≤ K + K * ((1 + C / θ) * (2 * J)) := by
  have hc : HasCompactSupport k := .of_support_subset_isCompact isCompact_Icc hs
  have hi : Integrable (fun t => ‖deriv k t‖) :=
    (hk.continuous_deriv le_rfl).norm.integrable_of_hasCompactSupport hc.deriv.norm
  have hn : ∀ t, 0 ≤ ‖deriv k t‖ := fun _ => norm_nonneg _
  have hul : clipped L J v ≤ L + J :=
    max_le (by linarith only [hJ]) (min_le_right _ _)
  have hll : L - J ≤ clipped L J v := le_max_left _ _
  have hp : 0 ≤ 1 + C / θ := by positivity
  exact ⟨add_nonneg (integral_nonneg hn)
    (mul_nonneg hK (mul_nonneg hp (sub_nonneg.mpr hul))),
    add_le_add ((setIntegral_le_integral hi (Filter.Eventually.of_forall hn)).trans hder)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith only [hll]) hp) hK)⟩

private theorem kernelControl_sub (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) {a b : ℝ} (h : b ≤ a)
    (K C θ : ℝ) :
    ‖k a - k b‖ + K * ((1 + C / θ) * (clipped L J a - clipped L J b)) ≤
      kernelControl k L J K C θ b - kernelControl k L J K C θ a := by
  have hc : HasCompactSupport k := .of_support_subset_isCompact isCompact_Icc hs
  have hi : Integrable (fun t => ‖deriv k t‖) :=
    (hk.continuous_deriv le_rfl).norm.integrable_of_hasCompactSupport hc.deriv.norm
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := a)
    (fun z _ => ((hk.differentiable one_ne_zero) z).hasDerivAt)
    ((hk.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le h] at he
  have hb : ‖k a - k b‖ ≤ ∫ t in Set.Ioc b a, ‖deriv k t‖ := by
    rw [← he]
    exact norm_integral_le_integral_norm _
  unfold kernelControl
  rw [← Set.Ioc_union_Ioi_eq_Ioi h, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi hi.integrableOn hi.integrableOn]
  linarith only [hb]

private theorem entryKernel_compare (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hK : ∀ v, k v ≤ K) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hd : 0 < d) (hd' : d ≤ d') (hl : 0 < ℓ) (hl' : ℓ ≤ ℓ')
    (ht : 0 < t) (ht' : t ≤ t') {A B : E} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hAB : ‖A - B‖ ≤ C * (log t' - log t)) :
    ‖entryKernel k θ t ℓ A d - entryKernel k θ t' ℓ' B d'‖ ≤
      kernelControl k L J K C θ (-log (d' + ℓ') - θ * log t') -
      kernelControl k L J K C θ (-log (d + ℓ) - θ * log t) := by
  let a := -log (d + ℓ) - θ * log t
  let b := -log (d' + ℓ') - θ * log t'
  have ha := add_pos hd hl
  have hb := add_pos (hd.trans_le hd') (hl.trans_le hl')
  have hσ := log_le_log ha (add_le_add hd' hl')
  have hτ := log_le_log ht ht'
  have hab : b ≤ a := sub_le_sub (neg_le_neg hσ) (mul_le_mul_of_nonneg_left hτ hθ.le)
  have hc : clipped L J b ≤ clipped L J a := max_le_max le_rfl (min_le_min hab le_rfl)
  have hfrac {s w : ℝ} (hs : 0 < s) (hw : 0 < w) {v : E} (hv : ‖v‖ ≤ 1) :
      ‖(s / (s + w)) • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.le (add_pos hs hw).le)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one (add_pos hs hw)).mpr (le_add_of_nonneg_right hw.le))).trans hv
  rw [entryKernel, entryKernel, mul_smul, mul_smul]
  refine le_trans ?_ (kernelControl_sub hk hs hab K C θ)
  refine kernel_product_bound (hfrac hd hl hA)
    (hfrac (hd.trans_le hd') (hl.trans_le hl') hB) (hp _) (hK _)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hc)) (fun h₁ h₂ => ?_)
  rw [clipped_eq (hs h₁), clipped_eq (hs h₂)]
  refine (scaled_sub_le hB (div_nonneg hd.le ha.le)
    ((div_le_one ha).mpr (le_add_of_nonneg_right hl.le))).trans ?_
  refine (add_le_add hAB (fraction_log_bound hd hd' hl hl')).trans ?_
  have h₁ : log (d' + ℓ') - log (d + ℓ) ≤ a - b := by
    unfold a b
    linarith only [mul_le_mul_of_nonneg_left hτ hθ.le]
  have h₂ : θ * (log t' - log t) ≤ a - b := by
    unfold a b
    linarith only [hσ]
  rw [add_mul, one_mul, add_comm]
  exact add_le_add h₁ ((mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hθ).mpr h₂) hC).trans_eq (by unfold a b; ring))

/-! ## The support interval in the mass coordinate -/

/-- The complete range of right lengths before the cutoff. -/
@[expose] noncomputable def rightRange (s : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) (u : Bias)
    (T : WithTop ℝ) (ξ : ℝ) : Set ℝ :=
  {d | ∃ y ∈ rightEntries s x u T, d ∈ entryBand s m y ξ}

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s)
  (hξ : ξ ∈ Set.Ioo (massStart s m x) (massStart s m x + m x))

private theorem right_time_mono (hxy : x < y) (hyz : y ≤ z) (u : Bias) :
    entryTime x y u ≤ entryTime x z u := by
  rw [entryTime, entryTime, ite_eq_left hxy, ite_eq_left (hxy.trans_le hyz)]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hyz _) (sub_pos.mpr (bias_lt_one u)).le

include hm in
private theorem cell_order {a b : ℝ} (hy : y ∈ s) (ha : a ∈ massCell s m y)
    (hb : b ∈ massCell s m z) (hab : b ≤ a) : z ≤ y := by
  exact le_of_not_gt fun h => ha.2.not_ge ((massStart_add_le hm hy h).trans (hb.1.trans hab))

include hm hx in
theorem rightRange_lower (hd : d ∈ rightRange s m x u T ξ) :
    massStart s m x + m x ≤ ξ + d := by
  obtain ⟨y, hy, hd⟩ := hd
  exact (massStart_add_le hm hx (mem_filter.mp hy).2.1).trans (mem_entryBand_iff.mp hd).1

include hm hx in
/-- Right-entry intervals have no gaps, even when left entries occur
between them or the cutoff is finite. -/
theorem mem_rightRange_of_le (hd' : d' ∈ rightRange s m x u T ξ)
    (hl : massStart s m x + m x ≤ ξ + d) (hle : d ≤ d') :
    d ∈ rightRange s m x u T ξ := by
  obtain ⟨y, hy, hd'⟩ := hd'
  obtain ⟨hy, hxy, hT⟩ := mem_filter.mp hy
  have hright := mem_entryBand_iff.mp hd'
  let r := s.filter (fun z => massStart s m z ≤ ξ + d)
  have hxr : x ∈ r := mem_filter.mpr
    ⟨hx, (le_add_of_nonneg_right (hm x hx).le).trans hl⟩
  obtain ⟨z, hz, hmax⟩ := r.exists_max_image id ⟨x, hxr⟩
  have hxz : x ≤ z := hmax x hxr
  obtain ⟨hz, hleft⟩ := mem_filter.mp hz
  have hzy : z ≤ y := le_of_not_gt fun h =>
    hright.2.not_ge ((massStart_add_le hm hy h).trans (hleft.trans (add_le_add_right hle ξ)))
  have hb : ξ + d < massStart s m z + m z := by
    rcases hzy.eq_or_lt with rfl | hzy
    · exact (add_le_add_right hle ξ).trans_lt hright.2
    obtain ⟨w, hw, hmin⟩ := (s.filter (fun w => z < w)).exists_min_image id
      ⟨y, mem_filter.mpr ⟨hy, hzy⟩⟩
    obtain ⟨hw, hzw⟩ := mem_filter.mp hw
    have he : (s.filter fun a => z ≤ a ∧ a < w) = {z} := by
      ext a
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨ha, hza, haw⟩
        exact hza.eq_of_not_lt (fun h => haw.not_ge (hmin a (mem_filter.mpr ⟨ha, h⟩))) |>.symm
      · rintro rfl
        exact ⟨hz, le_rfl, hzw⟩
    have hw' : ξ + d < massStart s m w :=
      lt_of_not_ge fun h => hzw.not_ge (hmax w (mem_filter.mpr ⟨hw, h⟩))
    have hmass := massStart_sub s m hzw.le
    rw [he, sum_singleton] at hmass
    linarith only [hmass, hw']
  have hxz' := hxz.lt_of_ne (by rintro rfl; exact hb.not_ge hl)
  exact ⟨z, mem_filter.mpr ⟨hz, hxz',
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr (right_time_mono hxz' hzy u)) hT⟩,
    mem_entryBand_iff.mpr ⟨hleft, hb⟩⟩

/-- The kernel for the full range of right entries at fixed `ξ`. -/
@[expose] noncomputable def rightKernel (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (u : Bias) (x ξ d : ℝ) : E :=
  ∑ y ∈ rightEntries s x u T, (entryBand s m y ξ).indicator
    (entryKernel k θ (entryTime x y u) (leftSpan s m x y u ξ) (Y u x y)) d

include hm in
theorem rightKernel_eq (hy : y ∈ rightEntries s x u T) (hd : d ∈ entryBand s m y ξ)
    (k : ℝ → ℝ) (θ : ℝ) (Y : Bias → ℝ → ℝ → E) :
    rightKernel s m k θ T Y u x ξ d =
      entryKernel k θ (entryTime x y u) (leftSpan s m x y u ξ) (Y u x y) d := by
  unfold rightKernel
  rw [sum_eq_single_of_mem y hy, Set.indicator_of_mem hd]
  intro z hz hne
  refine Set.indicator_of_notMem (fun hd' => ?_) _
  rcases hne.lt_or_gt with h | h
  · exact Set.disjoint_left.mp (entryBand_disjoint hm (mem_filter.mp hz).1 h ξ) hd' hd
  · exact Set.disjoint_left.mp (entryBand_disjoint hm (mem_filter.mp hy).1 h ξ) hd hd'

theorem rightKernel_eq_zero (hd : d ∉ rightRange s m x u T ξ)
    (k : ℝ → ℝ) (θ : ℝ) (Y : Bias → ℝ → ℝ → E) :
    rightKernel s m k θ T Y u x ξ d = 0 :=
  sum_eq_zero fun y hy => Set.indicator_of_notMem (fun h => hd ⟨y, hy, h⟩) _

include hm hx hξ in
theorem norm_rightKernel_le (hp : ∀ v, 0 ≤ k v) (hK : ∀ v, k v ≤ K) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (hY : ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1) (d : ℝ) :
    ‖rightKernel s m k θ T Y u x ξ d‖ ≤ K := by
  by_cases hd : d ∈ rightRange s m x u T ξ
  · obtain ⟨y, hy, hd⟩ := hd
    rw [rightKernel_eq hm hy hd]
    obtain ⟨hy, hxy, _⟩ := mem_filter.mp hy
    simpa only [div_one] using norm_entryKernel_le (hY y hy hxy) hp
      (C := K) (J := 1) (fun v => by rw [div_one]; exact hK v) θ (entryTime x y u)
      ((rightBase_pos hm hx hxy hξ).trans_le hd.1) (leftSpan_pos hm hxy hξ u)
  · rw [rightKernel_eq_zero hd, norm_zero]
    exact (hp 0).trans (hK 0)

private theorem time_log_gap (hxy : x < y) (hyz : y ≤ z) (u : Bias) :
    |log (|y - x| / |z - x|)| = log (entryTime x z u) - log (entryTime x y u) := by
  have hxz := hxy.trans_le hyz
  have hy := sub_pos.mpr hxy
  have hz := sub_pos.mpr hxz
  have hu := sub_pos.mpr (bias_lt_one u)
  rw [entryTime, entryTime, ite_eq_left hxz, ite_eq_left hxy,
    abs_of_pos hy, abs_of_pos hz, log_div hy.ne' hz.ne',
    abs_of_nonpos (sub_nonpos.mpr (log_le_log hy (sub_le_sub_right hyz x))),
    log_div hz.ne' hu.ne', log_div hy.ne' hu.ne']
  ring

include hm hx hξ in
private theorem rightKernel_compare (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ v, 0 ≤ k v)
    (hK : ∀ v, k v ≤ K) (hC : 0 ≤ C) (hθ : 0 < θ)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1)
    (hLip : ∀ y ∈ s, ∀ z ∈ s, x < y → x < z →
      ‖Y u x y - Y u x z‖ ≤ C * |log (|y - x| / |z - x|)|)
    (hy : y ∈ rightEntries s x u T) (hz : z ∈ rightEntries s x u T)
    (hd : d ∈ entryBand s m y ξ) (hd' : d' ∈ entryBand s m z ξ) (hle : d ≤ d') :
    ‖rightKernel s m k θ T Y u x ξ d - rightKernel s m k θ T Y u x ξ d'‖ ≤
      kernelControl k L J K C θ (-log (d' + leftSpan s m x z u ξ) - θ * log (entryTime x z u)) -
      kernelControl k L J K C θ (-log (d + leftSpan s m x y u ξ) - θ * log (entryTime x y u)) := by
  rw [rightKernel_eq hm hy hd, rightKernel_eq hm hz hd']
  obtain ⟨hy, hxy, _⟩ := mem_filter.mp hy
  obtain ⟨hz, hxz, _⟩ := mem_filter.mp hz
  have hyz := cell_order hm hz (mem_entryBand_iff.mp hd') (mem_entryBand_iff.mp hd)
    (add_le_add_right hle ξ)
  have h := hLip y hy z hz hxy hxz
  rw [time_log_gap hxy hyz u] at h
  exact entryKernel_compare hk hs hp hK hC hθ
    ((rightBase_pos hm hx hxy hξ).trans_le hd.1) hle (leftSpan_pos hm hxy hξ u)
    (leftSpan_mono hm hxy hyz u ξ) (entryTime_pos hxy.ne' u) (right_time_mono hxy hyz u)
    (hY y hy hxy) (hY z hz hxz) h

omit [InnerProductSpace ℝ E] in
private theorem variation_le_of_control {g : ℝ → E} {M : ℝ} (P : ℝ → ℝ)
    (hb : ∀ d, 0 ≤ P d ∧ P d ≤ M)
    (hc : ∀ d d', d ≤ d' → ‖g d - g d'‖ ≤ P d' - P d) :
    eVariationOn g Set.univ ≤ ENNReal.ofReal M := by
  apply iSup_le
  rintro ⟨n, w, hw, _⟩
  change (∑ i ∈ range n, edist (g (w (i + 1))) (g (w i))) ≤ _
  simp only [edist_dist, dist_eq_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_
    ((sub_le_self (P (w n)) (hb (w 0)).1).trans (hb (w n)).2))
  rw [← sum_range_sub (fun i => P (w i))]
  refine sum_le_sum fun i _ => ?_
  rw [norm_sub_rev]
  exact hc _ _ (hw (Nat.le_succ i))

include hm hx hξ in
private theorem rightKernel_variation (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ v, 0 ≤ k v)
    (hK : ∀ v, k v ≤ K) (hder : (∫ t, ‖deriv k t‖) ≤ K) (hJ : 0 ≤ J)
    (hC : 0 ≤ C) (hθ : 0 < θ) (T : WithTop ℝ)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1)
    (hLip : ∀ y ∈ s, ∀ z ∈ s, x < y → x < z →
      ‖Y u x y - Y u x z‖ ≤ C * |log (|y - x| / |z - x|)|) :
    eVariationOn (rightKernel s m k θ T Y u x ξ) Set.univ ≤
      ENNReal.ofReal (3 * K + K * ((1 + C / θ) * (2 * J))) := by
  classical
  let R := rightRange s m x u T ξ
  let M := 3 * K + K * ((1 + C / θ) * (2 * J))
  have hk₀ := (hp 0).trans (hK 0)
  have hM : 0 ≤ M := by unfold M; positivity
  have hex (d : ℝ) : ∃ y, d ∈ R → y ∈ rightEntries s x u T ∧ d ∈ entryBand s m y ξ := by
    by_cases h : d ∈ R
    · obtain ⟨y, hy, hd⟩ := h
      exact ⟨y, fun _ => ⟨hy, hd⟩⟩
    · exact ⟨x, fun hd => False.elim (h hd)⟩
  obtain ⟨p, hp'⟩ := Classical.axiomOfChoice hex
  let U := fun d => -log (d + leftSpan s m x (p d) u ξ) - θ * log (entryTime x (p d) u)
  let P := fun d => if d ∈ R then K + kernelControl k L J K C θ (U d)
    else if massStart s m x + m x ≤ ξ + d then M else 0
  have hactive (d : ℝ) (hd : d ∈ R) : K ≤ P d ∧ P d ≤ M - K := by
    obtain ⟨hl, hr⟩ := kernelControl_bounds hk hs hder hk₀ hC hθ hJ (U d)
    unfold P
    rw [ite_eq_left hd]
    exact ⟨le_add_of_nonneg_right hl, by unfold M; linarith only [hr]⟩
  have hi (d : ℝ) : 0 ≤ P d ∧ P d ≤ M := by
    by_cases hd : d ∈ R
    · exact ⟨hk₀.trans (hactive d hd).1, (hactive d hd).2.trans (sub_le_self _ hk₀)⟩
    unfold P
    rw [ite_eq_right hd]
    split <;> exact ⟨by linarith only [hM], by linarith only [hM]⟩
  have he (d : ℝ) (hd : d ∉ R) (h : massStart s m x + m x ≤ ξ + d) : P d = M := by
    unfold P
    rw [ite_eq_right hd, ite_eq_left h]
  have hn := norm_rightKernel_le hm hx hξ hp hK θ T Y hY
  refine variation_le_of_control P hi (fun d d' hdd => ?_)
  by_cases hd : d ∈ R
  · by_cases hd' : d' ∈ R
    · have h := rightKernel_compare hm hx hξ hk hs hp hK hC hθ Y hY hLip
        (hp' d hd).1 (hp' d' hd').1 (hp' d hd).2 (hp' d' hd').2 hdd
      unfold P
      rw [ite_eq_left hd, ite_eq_left hd', add_sub_add_left_eq_sub]
      exact h
    · have hr := (rightRange_lower hm hx hd).trans (add_le_add_right hdd ξ)
      rw [rightKernel_eq_zero hd', sub_zero, he d' hd' hr]
      exact (hn d).trans (by linarith only [(hactive d hd).2])
  · rw [rightKernel_eq_zero hd, zero_sub, norm_neg]
    by_cases hl : massStart s m x + m x ≤ ξ + d
    · have hd' : d' ∉ R := fun h => hd (mem_rightRange_of_le hm hx h hl hdd)
      rw [rightKernel_eq_zero hd', norm_zero, he d hd hl,
        he d' hd' (hl.trans (add_le_add_right hdd ξ)), sub_self]
    · have he' : P d = 0 := by unfold P; rw [ite_eq_right hd, ite_eq_right hl]
      rw [he', sub_zero]
      by_cases hd' : d' ∈ R
      · exact (hn d').trans (hactive d' hd').1
      · rw [rightKernel_eq_zero hd', norm_zero]
        exact (hi d').1

include hm hx hξ in
/-- Uniform variation bound from the smooth density hypotheses and
`l:lip`. The two terminal jumps and the variation of the density cost
at most `3 C₀/J` in total. -/
theorem eVariationOn_rightKernel_le {C₀ θmin : ℝ}
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hK : ∀ v, k v ≤ C₀ / J)
    (hder : (∫ t, ‖deriv k t‖) ≤ C₀ / J) (hJ : 1 ≤ J) (hC : 0 ≤ C)
    (hθ : 0 < θmin) (hmin : θmin ≤ θ) (T : WithTop ℝ)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1)
    (hLip : ∀ y ∈ s, ∀ z ∈ s, x < y → x < z →
      ‖Y u x y - Y u x z‖ ≤ C * |log (|y - x| / |z - x|)|) :
    eVariationOn (rightKernel s m k θ T Y u x ξ) Set.univ ≤
      ENNReal.ofReal (3 * C₀ + 2 * C₀ * (1 + C / θmin)) := by
  have hJ' := zero_lt_one.trans_le hJ
  have hC₀ : 0 ≤ C₀ := by
    simpa only [zero_mul] using ((le_div_iff₀ hJ').mp ((hp 0).trans (hK 0)))
  refine (rightKernel_variation hm hx hξ hk hs hp hK hder hJ'.le hC
    (hθ.trans_le hmin) T Y hY hLip).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show C₀ / J * ((1 + C / θ) * (2 * J)) = 2 * C₀ * (1 + C / θ) by field_simp]
  exact add_le_add (mul_le_mul_of_nonneg_left (div_le_self hC₀ hJ) (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_left hC hθ hmin) _)
      (by positivity))


/-- Joint measurability on the mass and length axes for each fixed atom
and bias. The finite sum is valid also away from the cell interior. -/
theorem stronglyMeasurable_rightKernel (s : Finset ℝ) (m : ℝ → ℝ) (hk : Continuous k)
    (θ : ℝ) (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (u : Bias) (x : ℝ) :
    StronglyMeasurable (Function.uncurry (rightKernel s m k θ T Y u x)) := by
  change StronglyMeasurable (fun p : ℝ × ℝ => rightKernel s m k θ T Y u x p.1 p.2)
  unfold rightKernel
  refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
  have hr : Measurable (fun p : ℝ × ℝ => rightBase s m y p.1) :=
    measurable_const.sub measurable_fst
  have hB : MeasurableSet {p : ℝ × ℝ | p.2 ∈ entryBand s m y p.1} :=
    (measurableSet_le hr measurable_snd).inter
      (measurableSet_lt measurable_snd (hr.add measurable_const))
  have hl : Measurable (fun p : ℝ × ℝ => leftSpan s m x y u p.1) :=
    measurable_fst.sub measurable_const
  have hσ := measurable_snd.add hl
  have hg : StronglyMeasurable (fun p : ℝ × ℝ => entryKernel k θ (entryTime x y u)
      (leftSpan s m x y u p.1) (Y u x y) p.2) :=
    ((hk.measurable.comp (hσ.log.neg.sub measurable_const)).mul
      (measurable_snd.div hσ)).stronglyMeasurable.smul stronglyMeasurable_const
  exact hg.indicator hB

include hm in
private theorem integrate_rightKernel (s₀ : ℝ → E → ℝ) (hz : ∀ d, s₀ d 0 = 0)
    (k : ℝ → ℝ) (θ : ℝ) (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E)
    (hi : ∀ y ∈ rightEntries s x u T,
      IntegrableOn (fun d => s₀ d
        (entryKernel k θ (entryTime x y u) (leftSpan s m x y u ξ) (Y u x y) d))
        (entryBand s m y ξ)) :
    Integrable (fun d => s₀ d (rightKernel s m k θ T Y u x ξ d)) ∧
    (∫ d, s₀ d (rightKernel s m k θ T Y u x ξ d)) =
      ∑ y ∈ rightEntries s x u T, ∫ d in entryBand s m y ξ, s₀ d
        (entryKernel k θ (entryTime x y u) (leftSpan s m x y u ξ) (Y u x y) d) := by
  let V := fun y d => s₀ d
    (entryKernel k θ (entryTime x y u) (leftSpan s m x y u ξ) (Y u x y) d)
  let F := fun y => (entryBand s m y ξ).indicator (V y)
  have he : (fun d => s₀ d (rightKernel s m k θ T Y u x ξ d)) =
      fun d => ∑ y ∈ rightEntries s x u T, F y d := by
    funext d
    by_cases h : d ∈ rightRange s m x u T ξ
    · obtain ⟨y, hy, hd⟩ := h
      rw [sum_eq_single_of_mem y hy, rightKernel_eq hm hy hd]
      · exact (Set.indicator_of_mem hd (V y)).symm
      intro z hz hne
      refine Set.indicator_of_notMem (fun hd' => ?_) _
      rcases hne.lt_or_gt with h | h
      · exact Set.disjoint_left.mp (entryBand_disjoint hm (mem_filter.mp hz).1 h ξ) hd' hd
      · exact Set.disjoint_left.mp (entryBand_disjoint hm (mem_filter.mp hy).1 h ξ) hd hd'
    · rw [rightKernel_eq_zero h, hz]
      exact (sum_eq_zero fun y hy => Set.indicator_of_notMem (fun hd => h ⟨y, hy, hd⟩) (V y)).symm
  have hF : ∀ y ∈ rightEntries s x u T, Integrable (F y) :=
    fun y hy => (hi y hy).integrable_indicator measurableSet_Ico
  rw [he]
  refine ⟨integrable_finsetSum _ hF, ?_⟩
  rw [integral_finsetSum _ hF]
  exact sum_congr rfl fun y _ => integral_indicator measurableSet_Ico

include hm hx hξ in
theorem integral_norm_rightKernel_div_le (hu : Set.InjOn (fun z => entryTime x z u) s)
    (T : WithTop ℝ) (hk : Continuous k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1) (hθ : 0 < θ)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1) :
    Integrable (fun d => ‖rightKernel s m k θ T Y u x ξ d‖ / d) ∧
      (∫ d, ‖rightKernel s m k θ T Y u x ξ d‖ / d) ≤ 1 := by
  have hi (y : ℝ) (hy : y ∈ rightEntries s x u T) : IntegrableOn (fun d =>
      ‖entryKernel k θ (entryTime x y u) (leftSpan s m x y u ξ) (Y u x y) d‖ / d)
      (entryBand s m y ξ) := by
    obtain ⟨hy, hxy, _⟩ := mem_filter.mp hy
    have hr := rightBase_pos hm hx hxy hξ
    have hl := leftSpan_pos hm hxy hξ u
    have hg := continuousOn_entryKernel (R := rightBase s m y ξ + m y) hk θ
      (entryTime x y u) (Y u x y) hr hl
    exact (hg.norm.div continuousOn_id (fun _ hd => (hr.trans_le hd.1).ne')).integrableOn_Icc
      |>.mono_set Set.Ico_subset_Icc_self
  obtain ⟨hi', he⟩ := integrate_rightKernel hm (fun d v => ‖v‖ / d)
    (by intro; simp) k θ T Y hi
  exact ⟨hi', he.trans_le (sum_integral_norm_entryKernel_le hm hx hu hξ T hk hs hp hone hθ Y hY)⟩

include hm hx hξ in
/-- In the exact mass-coordinate decomposition of `B_Y`, the first term
is the integral on the whole line with this zero-extended kernel. -/
theorem rightEdgeAtMass_eq_integral_add [CompleteSpace E] (hk : Continuous k) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (u : Bias) :
    let F := edgePartOne (massStep s m Z) ξ (rightKernel s m k θ T Y u x ξ)
    Integrable F ∧ rightEdgeAtMass s m k θ T Y Z u x ξ =
      (∫ d, F d) + rightPartTwo s m k θ T Y Z u x ξ := by
  let f := massStep s m Z
  let H := fun d (v : E) => inner ℝ v (f (ξ + d) - avgPlus f ξ d) / d
  have hi (y : ℝ) (hy : y ∈ rightEntries s x u T) :
      IntegrableOn (fun d => H d (entryKernel k θ (entryTime x y u)
        (leftSpan s m x y u ξ) (Y u x y) d)) (entryBand s m y ξ) := by
    obtain ⟨hy, hxy, _⟩ := mem_filter.mp hy
    exact (integrable_edgeParts hm hx hy hxy hξ hk θ u (Y u x y) Z).1
  obtain ⟨hi', he⟩ := integrate_rightKernel hm H (by intro; simp [H]) k θ T Y hi
  refine ⟨hi', ?_⟩
  unfold rightEdgeAtMass
  rw [sum_add_distrib]
  exact congrArg (· + rightPartTwo s m k θ T Y Z u x ξ) he.symm

end RemovableSingularityLean.OrderedLine
