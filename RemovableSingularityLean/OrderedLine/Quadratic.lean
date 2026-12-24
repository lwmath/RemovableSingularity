/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The ordered quadratic form of the interior average

Appendix. Work at a fixed endpoint and split the
central vector mass in half. Integration in the endpoint and comparison
with the original kernel are separate steps.
-/

public section

open scoped InnerProductSpace
open Finset Real

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Summation by parts for the half-mass convention at the central atom.
The lower bound retains the initial coefficient times the squared total mass. -/
theorem le_half_mass_sum (s : Finset ℝ) (p : ℝ → ℝ) (v : ℝ → E)
    (b : ℝ) (hb : ∀ x ∈ s, b ≤ p x) (hp : MonotoneOn p s) :
    b / 2 * ‖∑ x ∈ s, v x‖ ^ 2 ≤
      ∑ x ∈ s, p x * ⟪v x, (1 / 2 : ℝ) • v x + ∑ y ∈ s with x < y, v y⟫_ℝ := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp only [sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have hsub : (s : Set ℝ) ⊆ ↑(insert a s : Finset ℝ) :=
      fun x hx => mem_insert_of_mem hx
    have htail := ih (p a) (fun x hx =>
      hp (mem_insert_self a s) (mem_insert_of_mem hx) (ha x hx).le) (hp.mono hsub)
    have hsplit : (insert a s : Finset ℝ).filter (a < ·) = s := by
      rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem ha]
    rw [sum_insert hnot, sum_insert hnot, hsplit]
    calc
      _ ≤ p a / 2 * ‖v a + ∑ x ∈ s, v x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hb a (mem_insert_self a s)) zero_le_two) (sq_nonneg _)
      _ = p a * ⟪v a, (1 / 2 : ℝ) • v a + ∑ x ∈ s, v x⟫_ℝ +
          p a / 2 * ‖∑ x ∈ s, v x‖ ^ 2 := by
        rw [norm_add_sq_real, inner_add_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        ring
      _ ≤ _ := by
        refine add_le_add_right (htail.trans_eq ?_) _
        refine sum_congr rfl fun x hx => ?_
        rw [filter_insert, ite_eq_right (ha x hx).not_gt]

/-- The kernel envelope in the appendix. -/
@[expose] noncomputable def kernelEnvelope (k : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup ((fun s => exp (s - v) * k s) '' Set.Iic v)

variable {k : ℝ → ℝ}

private theorem envelope_bdd (hk : ∀ s, 0 ≤ k s) (hK : BddAbove (Set.range k)) (v : ℝ) :
    BddAbove ((fun s => exp (s - v) * k s) '' Set.Iic v) := by
  obtain ⟨M, hM⟩ := hK
  refine ⟨M, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (mul_le_of_le_one_left (hk s) (exp_le_one_iff.mpr (sub_nonpos.mpr hs))).trans
    (hM (Set.mem_range_self s))

theorem le_kernelEnvelope (hk : ∀ s, 0 ≤ k s) (hK : BddAbove (Set.range k)) (v : ℝ) :
    k v ≤ kernelEnvelope k v := by
  refine le_csSup (envelope_bdd hk hK v) ⟨v, le_rfl, ?_⟩
  simp only [sub_self, exp_zero, one_mul]

theorem monotone_exp_mul_kernelEnvelope (hk : ∀ s, 0 ≤ k s) (hK : BddAbove (Set.range k)) :
    Monotone (fun v => exp v * kernelEnvelope k v) := by
  intro v w hvw
  refine (le_div_iff₀' (exp_pos v)).mp ?_
  refine csSup_le ⟨_, v, le_rfl, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [le_div_iff₀' (exp_pos v)]
  calc
    exp v * (exp (s - v) * k s) = exp w * (exp (s - w) * k s) := by
      rw [← mul_assoc, ← exp_add, add_sub_cancel, ← mul_assoc, ← exp_add, add_sub_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_csSup (envelope_bdd hk hK w) ⟨s, le_trans hs hvw, rfl⟩) (exp_pos w).le

/-- Rewriting the right-hand coefficient at fixed endpoint in the appendix.
Here `d = z - x` and `a = 1 - u`. -/
private theorem right_coefficient_eq (f : ℝ → ℝ) {d a σ : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hσ : 0 < σ) (θ : ℝ) :
    let U := -log (σ * (d / a) ^ θ)
    f U / (d * σ) = d ^ (θ - 1) * (exp U * f U) / a ^ θ := by
  dsimp only
  have hdθ := rpow_pos_of_pos hd θ
  have haθ := rpow_pos_of_pos ha θ
  rw [exp_neg, exp_log (mul_pos hσ (rpow_pos_of_pos (div_pos hd ha) θ)),
    rpow_sub_one hd.ne', div_rpow hd.le ha.le]
  field_simp

private theorem right_coefficient_le (hk : ∀ s, 0 ≤ k s) (hK : BddAbove (Set.range k))
    {d d' a σ σ' θ : ℝ} (hd' : 0 < d') (hdd : d' ≤ d) (ha : 0 < a)
    (hσ' : 0 < σ') (hσσ : σ' ≤ σ) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    kernelEnvelope k (-log (σ * (d / a) ^ θ)) / (d * σ) ≤
      kernelEnvelope k (-log (σ' * (d' / a) ^ θ)) / (d' * σ') := by
  have hd := hd'.trans_le hdd
  have hσ := hσ'.trans_le hσσ
  have hU : -log (σ * (d / a) ^ θ) ≤ -log (σ' * (d' / a) ^ θ) := by
    refine neg_le_neg (log_le_log
      (mul_pos hσ' (rpow_pos_of_pos (div_pos hd' ha) θ)) ?_)
    exact mul_le_mul hσσ
      (rpow_le_rpow (div_pos hd' ha).le (div_le_div_of_nonneg_right hdd ha.le) hθ.le)
      (rpow_pos_of_pos (div_pos hd' ha) θ).le hσ.le
  rw [right_coefficient_eq _ hd ha hσ, right_coefficient_eq _ hd' ha hσ']
  refine div_le_div_of_nonneg_right ?_ (rpow_pos_of_pos ha θ).le
  exact mul_le_mul (rpow_le_rpow_of_nonpos hd' hdd (sub_nonpos.mpr hθ₁))
    (monotone_exp_mul_kernelEnvelope hk hK hU)
    (mul_nonneg (exp_pos _).le ((hk _).trans (le_kernelEnvelope hk hK _)))
    (rpow_pos_of_pos hd' _).le

/-- The nonnegative right contribution in the appendix, at fixed endpoint
`z` outside the support. The cutoff may be infinite. We sum the actual
vector masses, with half the central mass and the entire strict suffix. -/
theorem right_quadratic_nonneg (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E)
    (hm : ∀ x ∈ s, 0 < m x) (hk : ∀ v, 0 ≤ k v) (hK : BddAbove (Set.range k))
    {θ u : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hu : 0 ≤ u) (hu₁ : u < 1)
    (T : WithTop ℝ) (z : ℝ) (hz : z ∉ s) :
    let t := fun x => (z - x) / (1 - u)
    let σ := fun x => ∑ y ∈ s with x - u * t x ≤ y ∧ y ≤ z, m y
    let U := fun x => -log (σ x * t x ^ θ)
    let p := fun x => if (t x : WithTop ℝ) < T then
      kernelEnvelope k (U x) / ((z - x) * σ x) else 0
    let v := fun x => m x • Z x
    0 ≤ θ * ∑ x ∈ s with x < z, p x *
      ⟪v x, (1 / 2 : ℝ) • v x + ∑ y ∈ s with x < y ∧ y ≤ z, v y⟫_ℝ := by
  intro t σ U p v
  have ha := sub_pos.mpr hu₁
  let S := s.filter (· < z)
  have hmass (x : ℝ) (hx : x ∈ S) : 0 < σ x := by
    obtain ⟨hxs, hxz⟩ := mem_filter.mp hx
    have ht : 0 < t x := div_pos (sub_pos.mpr hxz) ha
    exact sum_pos (fun y hy => hm y (mem_filter.mp hy).1)
      ⟨x, mem_filter.mpr ⟨hxs, sub_le_self _ (mul_nonneg hu ht.le), hxz.le⟩⟩
  have hpos (x : ℝ) (hx : x ∈ S) : 0 ≤ p x := by
    dsimp only [p]
    split
    · exact div_nonneg ((hk _).trans (le_kernelEnvelope hk hK _))
        (mul_pos (sub_pos.mpr (mem_filter.mp hx).2) (hmass x hx)).le
    · exact le_rfl
  have hmono : MonotoneOn p S := by
    intro x hx y hy hxy
    have hd := sub_le_sub_left hxy z
    have ht : t y ≤ t x := div_le_div_of_nonneg_right hd ha.le
    have hσ : σ y ≤ σ x := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => (hm i (mem_filter.mp hi).1).le)
      intro i hi
      obtain ⟨his, hil, hir⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨his, (sub_le_sub hxy (mul_le_mul_of_nonneg_left ht hu)).trans hil, hir⟩
    by_cases hcut : (t x : WithTop ℝ) < T
    · have hcut' := lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht) hcut
      dsimp only [p]
      rw [ite_eq_left hcut, ite_eq_left hcut']
      exact right_coefficient_le hk hK (sub_pos.mpr (mem_filter.mp hy).2) hd ha
        (hmass y hy) hσ hθ hθ₁
    · change (if (t x : WithTop ℝ) < T then _ else _) ≤ p y
      rw [ite_eq_right hcut]
      exact hpos y hy
  have hsum := le_half_mass_sum S p v 0 hpos hmono
  rw [zero_div, zero_mul] at hsum
  refine mul_nonneg hθ.le (hsum.trans_eq ?_)
  refine sum_congr rfl fun x _ => ?_
  have hfilter : S.filter (x < ·) = s.filter (fun y => x < y ∧ y ≤ z) := by
    ext y
    simp only [S, mem_filter]
    constructor
    · rintro ⟨⟨hys, hyz⟩, hxy⟩
      exact ⟨hys, hxy, hyz.le⟩
    · rintro ⟨hys, hxy, hyz⟩
      exact ⟨⟨hys, hyz.lt_of_ne (fun he => hz (he ▸ hys))⟩, hxy⟩
  rw [hfilter]

/-- The left contribution in the appendix follows by reflecting the ordered
atoms, the masses and the field, and replacing `u` by `1 - u`. -/
theorem left_quadratic_nonneg (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E)
    (hm : ∀ x ∈ s, 0 < m x) (hk : ∀ v, 0 ≤ k v) (hK : BddAbove (Set.range k))
    {θ u : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hu : 0 < u) (hu₁ : u ≤ 1)
    (T : WithTop ℝ) (z : ℝ) (hz : z ∉ s) :
    let t := fun x => (x - z) / u
    let σ := fun x => ∑ y ∈ s with z ≤ y ∧ y ≤ x + (1 - u) * t x, m y
    let U := fun x => -log (σ x * t x ^ θ)
    let p := fun x => if (t x : WithTop ℝ) < T then
      kernelEnvelope k (U x) / ((x - z) * σ x) else 0
    let v := fun x => m x • Z x
    0 ≤ θ * ∑ x ∈ s with z < x, p x *
      ⟪v x, (1 / 2 : ℝ) • v x + ∑ y ∈ s with z ≤ y ∧ y < x, v y⟫_ℝ := by
  have hm' : ∀ x ∈ s.image Neg.neg, 0 < m (-x) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [neg_neg]
    exact hm y hy
  have hz' : -z ∉ s.image Neg.neg := by
    intro h
    obtain ⟨y, hy, he⟩ := mem_image.mp h
    exact hz (neg_injective he ▸ hy)
  have h := right_quadratic_nonneg (s.image Neg.neg) (fun x => m (-x)) (fun x => Z (-x))
    hm' hk hK hθ hθ₁ (sub_nonneg.mpr hu₁) (sub_lt_self _ hu) T (-z) hz'
  have hsub (x y : ℝ) : -x - -y = y - x := by ring
  have hbound (x y t : ℝ) : -x - t ≤ -y ↔ y ≤ x + t := by
    rw [show -x - t = -(x + t) by ring, neg_le_neg_iff]
  simpa only [filter_image, sum_image neg_injective.injOn, neg_neg, neg_lt_neg_iff,
    neg_le_neg_iff, sub_sub_cancel, hsub, hbound, and_comm] using h

end RemovableSingularityLean.OrderedLine
