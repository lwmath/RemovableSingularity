/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbWindow
public import RemovableSingularityLean.OrderedLine.OperatorBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing weighted means on moving intervals

When the first scalar coefficient is smaller, both weighted sums
contain a common part from the shortened first interval. Subtracting
that common part bounds the vector difference by the sum of unmatched
weights. The overlap fraction is an exponential of the level increment.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset ι} {i : ι} {p q : ι → ℝ} {m n k : ℝ → ℝ} {V W : ℝ → E}
  {δ θ t : ℝ}

private noncomputable def labelMass (p : ι → ℝ) (m : ℝ → ℝ)
    (i : ι) (u : Bias) (t : ℝ) (j : ι) : ℝ :=
  if entryTime (p i) (p j) u ≤ t then m (p j) else 0

private theorem sum_labelMass (hp : Set.InjOn p s) (m : ℝ → ℝ)
    (i : ι) (u : Bias) (ht : 0 < t) :
    ∑ j ∈ s, labelMass p m i u t j = intervalMass (s.image p) m (p i) u t := by
  rw [intervalMass_eq_sum_entries _ _ _ _ ht.le, sum_filter, sum_image hp]
  rfl

private theorem smul_interiorIntegrand (hp : Set.InjOn p s) (m k : ℝ → ℝ) (θ : ℝ)
    (V : ℝ → E) (i : ι) (u : Bias) (ht : 0 < t) :
    t • interiorIntegrand (s.image p) m k θ V (p i) u t =
      ∑ j ∈ s, (k (intervalLevel (s.image p) m θ (p i) u t) /
        intervalMass (s.image p) m (p i) u t * labelMass p m i u t j) • V (p j) := by
  unfold interiorIntegrand intervalLevel
  rw [smul_smul, ← div_div, mul_div_cancel₀ _ ht.ne', sum_filter, sum_image hp, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [labelMass, entryTime_le_iff _ _ _ ht.le]
  split <;> simp only [smul_smul, mul_zero, zero_smul, smul_zero]

private theorem norm_sub_sums_le_common (A B D : ι → ℝ) (Z : ι → E)
    (hZ : ∀ j ∈ s, ‖Z j‖ ≤ 1) (ha : ∀ j ∈ s, D j ≤ A j) (hb : ∀ j ∈ s, D j ≤ B j) :
    ‖(∑ j ∈ s, A j • Z j) - ∑ j ∈ s, B j • Z j‖ ≤
      (∑ j ∈ s, A j) + (∑ j ∈ s, B j) - 2 * ∑ j ∈ s, D j := by
  rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hZ j hj)).trans
    (abs_le.mpr ⟨by linarith only [ha j hj], by linarith only [hb j hj]⟩)

private theorem exp_level_sub_shortened {S : Finset ℝ} {x : ℝ} (hm : ∀ z ∈ S, 0 < m z)
    (hx : x ∈ S) (hθ : 0 < θ) (δ : ℝ) (u : Bias) (ht : 0 < t) :
    exp (intervalLevel S m θ x u t - intervalLevel S m θ x u (t / exp (δ / θ))) =
      exp (-δ) * intervalMass S m x u (t / exp (δ / θ)) / intervalMass S m x u t := by
  have ht' := div_pos ht (exp_pos (δ / θ))
  have ha := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht.le)
  have hb := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht'.le)
  have hpow := rpow_pos_of_pos ht θ
  rw [intervalLevel, intervalLevel, neg_sub_neg, exp_sub,
    exp_log (mul_pos hb (rpow_pos_of_pos ht' θ)), exp_log (mul_pos ha hpow),
    div_rpow ht.le (exp_pos _).le, ← exp_mul, div_mul_cancel₀ _ hθ.ne', exp_neg]
  field_simp

variable (hi : i ∈ s) (hp : Set.InjOn p s) (hq : Set.InjOn q s)
  (hm : ∀ z ∈ s.image p, 0 < m z) (hn : ∀ z ∈ s.image q, 0 < n z)
  (hθ : 0 < θ) (hθ' : θ ≤ 1) (hδ : 0 ≤ δ)
  (hside : ∀ j ∈ s, p i < p j ↔ q i < q j)
  (hw : ∀ j ∈ s, log (m (p j)) - log (n (q j)) ≤ δ)
  (hd : ∀ j ∈ s, j ≠ i → log |q j - q i| - log |p j - p i| ≤ δ)

include hi hp hq hm hn hθ hθ' hδ hside hw hd in
private theorem labelMass_overlap (u : Bias) (ht : 0 < t) (j : ι) (hj : j ∈ s) :
    let a := exp (-δ) * labelMass p m i u (t / exp (δ / θ)) j
    0 ≤ a ∧ a ≤ labelMass p m i u t j ∧ a ≤ labelMass q n i u t j := by
  have hm' := hm _ (mem_image_of_mem p hj)
  have hn' := hn _ (mem_image_of_mem q hj)
  dsimp only [labelMass]
  by_cases he : entryTime (p i) (p j) u ≤ t / exp (δ / θ)
  · have h₁ := he.trans (div_le_self ht.le (one_le_exp_iff.mpr (div_nonneg hδ hθ.le)))
    have h₂ := (entryTime_le_perturbed hi hp hq hθ hθ' hδ hside hd u j hj).trans
      ((le_div_iff₀' (exp_pos _)).mp he)
    rw [ite_eq_left he, ite_eq_left h₁, ite_eq_left h₂]
    refine ⟨mul_nonneg (exp_pos _).le hm'.le,
      mul_le_of_le_one_left hm'.le (exp_le_one_iff.mpr (neg_nonpos.mpr hδ)), ?_⟩
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact le_exp_mul_of_log_sub_le hm' hn' (hw j hj)
  · rw [ite_eq_right he, mul_zero]
    exact ⟨le_rfl, ite_nonneg hm'.le le_rfl, ite_nonneg hn'.le le_rfl⟩

include hi hp hq hm hn hθ hθ' hδ hside hw hd in
theorem intervalLevel_perturb_le (u : Bias) (ht : 0 < t) :
    intervalLevel (s.image q) n θ (q i) u t ≤
      intervalLevel (s.image p) m θ (p i) u (t / exp (δ / θ)) := by
  have ht' := div_pos ht (exp_pos (δ / θ))
  have h := intervalMass_le_perturbed hi hp hq hm hn hθ hθ' hδ hside hw hd u ht'.le
  rw [mul_div_cancel₀ _ (exp_pos _).ne'] at h
  have ha := (hm _ (mem_image_of_mem p hi)).trans_le
    (mass_le_intervalMass hm (mem_image_of_mem p hi) u ht'.le)
  refine neg_le_neg (log_le_log (mul_pos ha (rpow_pos_of_pos ht' θ)) ?_)
  rw [div_rpow ht.le (exp_pos _).le, ← exp_mul, div_mul_cancel₀ _ hθ.ne', ← mul_div_assoc,
    div_le_iff₀' (exp_pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (rpow_nonneg ht.le θ)

include hi hp hq hm hn hθ hθ' hδ hside hw hd in
theorem norm_interiorIntegrand_sub_of_coeff_le (hk : ∀ v, 0 ≤ k v)
    (hV : ∀ j ∈ s, ‖V (p j)‖ ≤ 1) (hVW : ∀ j ∈ s, V (p j) = W (q j))
    (u : Bias) (ht : 0 < t)
    (hc : k (intervalLevel (s.image p) m θ (p i) u t) / intervalMass (s.image p) m (p i) u t ≤
      k (intervalLevel (s.image q) n θ (q i) u t) / intervalMass (s.image q) n (q i) u t) :
    let a := intervalLevel (s.image p) m θ (p i) u t
    let a' := intervalLevel (s.image p) m θ (p i) u (t / exp (δ / θ))
    let b := intervalLevel (s.image q) n θ (q i) u t
    t * ‖interiorIntegrand (s.image p) m k θ V (p i) u t -
      interiorIntegrand (s.image q) n k θ W (q i) u t‖ ≤
      (k b - k a) + 2 * (k a * (1 - exp (a - a'))) := by
  intro a a' b
  let c := k a / intervalMass (s.image p) m (p i) u t
  let d := k b / intervalMass (s.image q) n (q i) u t
  have ha := (hm _ (mem_image_of_mem p hi)).trans_le
    (mass_le_intervalMass hm (mem_image_of_mem p hi) u ht.le)
  have hb := (hn _ (mem_image_of_mem q hi)).trans_le
    (mass_le_intervalMass hn (mem_image_of_mem q hi) u ht.le)
  have hcp : 0 ≤ c := div_nonneg (hk a) ha.le
  let r := t / exp (δ / θ)
  have he := labelMass_overlap hi hp hq hm hn hθ hθ' hδ hside hw hd u ht
  have h := norm_sub_sums_le_common (s := s)
    (fun j => c * labelMass p m i u t j) (fun j => d * labelMass q n i u t j)
    (fun j => c * (exp (-δ) * labelMass p m i u r j)) (fun j => V (p j)) hV
    (fun j hj => mul_le_mul_of_nonneg_left (he j hj).2.1 hcp)
    (fun j hj => mul_le_mul hc (he j hj).2.2 (he j hj).1 (hcp.trans hc))
  have hZ : (∑ j ∈ s, (d * labelMass q n i u t j) • V (p j)) =
      ∑ j ∈ s, (d * labelMass q n i u t j) • W (q j) :=
    sum_congr rfl fun j hj => by rw [hVW j hj]
  rw [hZ, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_labelMass hp m i u ht, sum_labelMass hq n i u ht,
    sum_labelMass hp m i u (show 0 < r from div_pos ht (exp_pos _))] at h
  conv_lhs => lhs; rw [← Real.norm_of_nonneg ht.le]
  rw [← norm_smul, smul_sub,
    smul_interiorIntegrand hp m k θ V i u ht, smul_interiorIntegrand hq n k θ W i u ht]
  refine h.trans_eq ?_
  unfold c d
  rw [div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne',
    show exp (a - a') = exp (-δ) * intervalMass (s.image p) m (p i) u r /
      intervalMass (s.image p) m (p i) u t from
        exp_level_sub_shortened hm (mem_image_of_mem p hi) hθ δ u ht]
  ring

end RemovableSingularityLean.OrderedLine
