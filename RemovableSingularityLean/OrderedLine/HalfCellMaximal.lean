/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.EdgeCancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-sided maximal estimate on the mass intervals

Appendix. The sum of the two terms is constant on the
cell interior. On its left half, the forward averages of the step
function are at most twice the forward maximal function on the atoms.
This allows the discrete maximal estimate to be used in the proof for
the actual right entries without requiring a second covering theorem.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E]
variable {s : Finset ℝ} {m : ℝ → ℝ} {x y ξ d : ℝ}

/-- The forward mean of the norm over the atoms of a closed interval. -/
@[expose] noncomputable def forwardMean (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E) (x y : ℝ) : ℝ :=
  (∑ z ∈ s with x ≤ z ∧ z ≤ y, m z * ‖Z z‖) / (∑ z ∈ s with x ≤ z ∧ z ≤ y, m z)

/-- The largest forward average of the norm over closed intervals at `x`. -/
@[expose] noncomputable def forwardMax (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E) (x : ℝ) : ℝ :=
  sSup (insert 0 (forwardMean s m Z x '' (s : Set ℝ)))

private theorem forward_bdd (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E) (x : ℝ) :
    BddAbove (insert 0 (forwardMean s m Z x '' (s : Set ℝ))) :=
  ((s.finite_toSet.image _).insert _).bddAbove

theorem forwardMax_nonneg (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E) (x : ℝ) :
    0 ≤ forwardMax s m Z x :=
  le_csSup (forward_bdd s m Z x) (Set.mem_insert _ _)

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s)

include hm hx in
private theorem forward_den_pos (hxy : x ≤ y) :
    0 < ∑ z ∈ s with x ≤ z ∧ z ≤ y, m z :=
  sum_pos (fun z hz => hm z (mem_filter.mp hz).1) ⟨x, mem_filter.mpr ⟨hx, le_rfl, hxy⟩⟩

include hm in
theorem sum_sq_forwardMax_le (Z : ℝ → E) :
    (∑ x ∈ s, m x * forwardMax s m Z x ^ 2) ≤ 16 * ∑ x ∈ s, m x * ‖Z x‖ ^ 2 := by
  refine sum_sq_le_of_interval_means hm (fun x => ‖Z x‖) (forwardMax s m Z)
    (fun _ _ => norm_nonneg _) (fun x _ => forwardMax_nonneg s m Z x) ?_
  intro x hx v hv h
  by_contra hn
  refine h.not_ge (csSup_le ⟨_, Set.mem_insert _ _⟩ ?_)
  rintro r (rfl | ⟨y, hy, rfl⟩)
  · exact hv.le
  unfold forwardMean
  by_cases hxy : x ≤ y
  · rw [div_le_iff₀' (forward_den_pos hm hx hxy)]
    exact le_of_not_gt fun hw => hn ⟨x, y, le_rfl, hxy, hw⟩
  · have he : (s.filter fun z => x ≤ z ∧ z ≤ y) = ∅ := by
      exact filter_eq_empty_iff.mpr fun _ _ h => hxy (h.1.trans h.2)
    rw [he, sum_empty, sum_empty, zero_div]
    exact hv.le

include hm hx in
private theorem forward_closed (Z : ℝ → E) (hy : y ∈ s) (hxy : x ≤ y) :
    (∑ z ∈ s with x ≤ z ∧ z ≤ y, m z * ‖Z z‖) ≤
      (∑ z ∈ s with x ≤ z ∧ z ≤ y, m z) * forwardMax s m Z x := by
  rw [← div_le_iff₀' (forward_den_pos hm hx hxy)]
  exact le_csSup (forward_bdd s m Z x) (Or.inr ⟨y, hy, rfl⟩)

include hm hx in
theorem norm_le_forwardMax (Z : ℝ → E) : ‖Z x‖ ≤ forwardMax s m Z x := by
  have he : (s.filter fun z => x ≤ z ∧ z ≤ x) = {x} := by
    ext z
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => h.2.2.antisymm h.2.1, by rintro rfl; exact ⟨hx, le_rfl, le_rfl⟩⟩
  have h := forward_closed hm hx Z hx le_rfl
  rw [he, sum_singleton, sum_singleton] at h
  exact (mul_le_mul_iff_right₀ (hm x hx)).mp h

include hm hx in
private theorem forward_open (Z : ℝ → E) (y : ℝ) :
    (∑ z ∈ s with x ≤ z ∧ z < y, m z * ‖Z z‖) ≤
      (∑ z ∈ s with x ≤ z ∧ z < y, m z) * forwardMax s m Z x := by
  let r := s.filter (fun z => x ≤ z ∧ z < y)
  by_cases h : r.Nonempty
  · obtain ⟨z, hz, hmax⟩ := r.exists_max_image id h
    obtain ⟨hz, hxz, hzy⟩ := mem_filter.mp hz
    have he : (s.filter fun t => x ≤ t ∧ t < y) = s.filter (fun t => x ≤ t ∧ t ≤ z) :=
      filter_congr fun t ht => ⟨fun h => ⟨h.1, hmax t (mem_filter.mpr ⟨ht, h⟩)⟩,
        fun h => ⟨h.1, h.2.trans_lt hzy⟩⟩
    rw [he]
    exact forward_closed hm hx Z hz hxz
  · have he : (s.filter fun z => x ≤ z ∧ z < y) = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [he, sum_empty, sum_empty, zero_mul]

include hm in
private theorem massStep_norm (Z : ℝ → E) (ξ : ℝ) :
    ‖massStep s m Z ξ‖ = massStep s m (fun y => ‖Z y‖) ξ := by
  by_cases h : ∃ y ∈ s, ξ ∈ massCell s m y
  · obtain ⟨y, hy, hξ⟩ := h
    rw [massStep_eq hm _ hy hξ, massStep_eq hm _ hy hξ]
  rw [massStep_eq_zero _ _ Z h, massStep_eq_zero _ _ _ h, norm_zero]

include hm hx in
private theorem forward_partial (Z : ℝ → E) (hy : y ∈ s) (hxy : x ≤ y)
    {q : ℝ} (hq : q ∈ Set.Icc 0 (m y)) :
    (∑ z ∈ s with x ≤ z ∧ z < y, m z * ‖Z z‖) + q * ‖Z y‖ ≤
      ((massStart s m y - massStart s m x) + q) * forwardMax s m Z x := by
  rw [massStart_sub s m hxy, add_mul]
  rcases le_total ‖Z y‖ (forwardMax s m Z x) with h | h
  · exact add_le_add (forward_open hm hx Z y) (mul_le_mul_of_nonneg_left h hq.1)
  have he : (s.filter fun z => x ≤ z ∧ z ≤ y) =
      insert y (s.filter fun z => x ≤ z ∧ z < y) := by
    ext z
    rw [mem_filter, mem_insert, mem_filter]
    constructor
    · rintro ⟨hz, hxz, hzy⟩
      exact hzy.eq_or_lt.imp_right fun h => ⟨hz, hxz, h⟩
    · rintro (rfl | ⟨hz, hxz, hzy⟩)
      · exact ⟨hy, hxy, le_rfl⟩
      · exact ⟨hz, hxz, hzy.le⟩
  have hh := forward_closed hm hx Z hy hxy
  have hn : y ∉ s.filter (fun z => x ≤ z ∧ z < y) := by simp
  rw [he, sum_insert hn, sum_insert hn] at hh
  linarith only [hh, mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr h)]

include hm hx in
private theorem integral_full_prefix (Z : ℝ → E) {b : ℝ} (hb : massStart s m x < b) :
    (∫ t in Set.Ico (massStart s m x) b, ‖massStep s m Z t‖) ≤
      (b - massStart s m x) * forwardMax s m Z x := by
  let r := s.filter (fun y => massStart s m y < b)
  have hx' : x ∈ r := mem_filter.mpr ⟨hx, hb⟩
  obtain ⟨y, hy, hmax⟩ := r.exists_max_image id ⟨x, hx'⟩
  have hxy : x ≤ y := hmax x hx'
  obtain ⟨hy, hyb⟩ := mem_filter.mp hy
  let q := min b (massStart s m y + m y) - massStart s m y
  have hq : q ∈ Set.Icc 0 (m y) :=
    ⟨sub_nonneg.mpr (le_min hyb.le (le_add_of_nonneg_right (hm y hy).le)),
      sub_le_iff_le_add'.mpr (min_le_right _ _)⟩
  have hq' : q ≤ b - massStart s m y := sub_le_sub_right (min_le_left _ _) _
  have he : (∫ t in Set.Ico (massStart s m y) b, ‖massStep s m Z t‖) = q * ‖Z y‖ := by
    have hc : Set.EqOn (fun t => ‖massStep s m Z t‖)
        ((massCell s m y).indicator (fun _ => ‖Z y‖)) (Set.Ico (massStart s m y) b) := by
      intro t ht
      dsimp only
      by_cases h : t ∈ massCell s m y
      · rw [massStep_eq hm _ hy h, Set.indicator_of_mem h]
      rw [Set.indicator_of_notMem h, massStep_eq_zero, norm_zero]
      rintro ⟨z, hz, hzt⟩
      have hzy : z ≤ y := hmax z (mem_filter.mpr ⟨hz, hzt.1.trans_lt ht.2⟩)
      rcases hzy.eq_or_lt with rfl | hzy
      · exact h hzt
      · exact hzt.2.not_ge ((massStart_add_le hm hz hzy).trans ht.1)
    rw [setIntegral_congr_fun measurableSet_Ico hc, massCell, setIntegral_indicator measurableSet_Ico,
      Set.Ico_inter_Ico, max_self, setIntegral_const, volume_real_Ico, max_eq_left hq.1, smul_eq_mul]
  have hi := (integrable_massStep s m Z).norm
  have hs := monotone_massStart hm hxy
  have hd : Disjoint (Set.Ico (massStart s m x) (massStart s m y)) (Set.Ico (massStart s m y) b) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.not_ge h'.1
  rw [← Set.Ico_union_Ico_eq_Ico hs hyb.le, setIntegral_union hd measurableSet_Ico
    hi.integrableOn hi.integrableOn, he]
  have hp := integral_massStep_Ico hm (fun z => ‖Z z‖) x y
  simp only [← massStep_norm hm Z, smul_eq_mul] at hp
  rw [hp]
  exact (forward_partial hm hx Z hy hxy hq).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hq']) (forwardMax_nonneg s m Z x))

include hm hx in
/-- Uniform forward-mean bound on the left half of every mass cell.
Combined with `sum_sq_forwardMax_le`, the majorant has a universal
squared-norm bound, even for arbitrarily different adjacent masses. -/
theorem integral_massStep_forward_le (Z : ℝ → E)
    (hξ : ξ ∈ Set.Icc (massStart s m x) (massStart s m x + m x / 2))
    (hd : 0 < d) :
    (∫ t in Set.Ioc 0 d, ‖massStep s m Z (ξ + t)‖) ≤ d * (2 * forwardMax s m Z x) := by
  rw [← intervalIntegral.integral_of_le hd.le,
    intervalIntegral.integral_comp_add_left (fun t => ‖massStep s m Z t‖), add_zero,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hd.le),
    ← integral_Ico_eq_integral_Ioc]
  rcases le_total (ξ + d) (massStart s m x + m x) with h | h
  · rw [setIntegral_congr_fun (g := fun _ => ‖Z x‖) measurableSet_Ico
      (fun t ht => congrArg norm (massStep_eq hm Z hx ⟨hξ.1.trans ht.1, ht.2.trans_le h⟩)),
      setIntegral_const, volume_real_Ico, add_sub_cancel_left, max_eq_left hd.le, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [norm_le_forwardMax hm hx Z, norm_nonneg (Z x)]) hd.le
  · have hb := hξ.1.trans_lt (lt_add_of_pos_right ξ hd)
    have hsub := Set.Ico_subset_Ico (b₁ := ξ + d) hξ.1 le_rfl
    refine le_trans (setIntegral_mono_set (integrable_massStep s m Z).norm.integrableOn
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hsub)) ?_
    refine (integral_full_prefix hm hx Z hb).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h, hξ.2]) (forwardMax_nonneg s m Z x)

end RemovableSingularityLean.OrderedLine
