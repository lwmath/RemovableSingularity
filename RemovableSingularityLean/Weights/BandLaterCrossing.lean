/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandUniformCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing later counts with different central sheets

§6. Admit the old interval by an additive enlargement
before compensating for the change in mass. The matching neither
fixes the central label nor preserves signs.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset Real OrderedLine

variable {s r : Finset ℝ} {m n : ℝ → ℝ} {θ T δ p : ℝ}

private theorem band_later_mass (hm : ∀ i ∈ s, 0 < m i) (hn : ∀ i ∈ r, 0 < n i)
    (u : Bias) {t b : ℝ} (hb : t + 4*p ≤ b)
    (h : ∃ f : ℝ → ℝ, Set.InjOn f (↑(s.filter fun i => -u.val*t ≤ i ∧ i ≤ (1-u.val)*t)) ∧ ∀ i ∈ s,
      -u.val*t ≤ i → i ≤ (1-u.val)*t →
      f i ∈ r ∧ |f i-i| ≤ p ∧ log (m i) - log (n (f i)) ≤ δ) :
    intervalMass s m 0 u t ≤ exp δ * intervalMass r n 0 u b := by
  obtain ⟨f,hf,H⟩ := h
  let I := s.filter fun i => 0-u.val*t ≤ i ∧ i ≤ 0+(1-u.val)*t
  let J := r.filter fun i => 0-u.val*b ≤ i ∧ i ≤ 0+(1-u.val)*b
  have hh (i) (hi : i ∈ I) := H i (mem_filter.mp hi).1
    (by linarith only [(mem_filter.mp hi).2.1]) (by linarith only [(mem_filter.mp hi).2.2])
  have hsub : I.image f ⊆ J := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hr,hd,_⟩ := hh _ hi
    have hp := (abs_nonneg _).trans hd
    refine mem_filter.mpr ⟨hr,?_,?_⟩
    · linarith only [(mem_filter.mp hi).2.1,(abs_le.mp hd).1,
        mul_le_mul_of_nonneg_left hb (bias_pos u).le,
        mul_le_mul_of_nonneg_right u.property.1 hp]
    linarith only [(mem_filter.mp hi).2.2,(abs_le.mp hd).2,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (bias_lt_one u).le),
      mul_le_mul_of_nonneg_right u.property.2 hp]
  change ∑ i ∈ I, m i ≤ exp δ * ∑ j ∈ J, n j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => (hn _ (mem_filter.mp hj).1).le)) (exp_pos δ).le)
  have hfi : Set.InjOn f I := by simpa only [I,zero_sub,zero_add,neg_mul] using hf
  rw [sum_image hfi,mul_sum]
  exact sum_le_sum fun i hi => le_exp_mul_of_log_sub_le (hm i (mem_filter.mp hi).1)
    (hn _ (hh i hi).1) (hh i hi).2.2

theorem band_later_crossing (hm : ∀ i ∈ s, 0 < m i) (hn : ∀ i ∈ r, 0 < n i)
    (hs : 0 ∈ s) (hr : 0 ∈ r) (hθ : 0 < θ) (hT : 0 < T)
    (hp : 0 ≤ p) (hδ : 0 ≤ δ) (u : Bias) (v : ℝ)
    (h : ∀ t : ℝ, 0 < t → t < T → (t+4*p)*exp (δ/θ) < T →
      ∃ f : ℝ → ℝ, Set.InjOn f (↑(s.filter fun i => -u.val*t ≤ i ∧ i ≤ (1-u.val)*t)) ∧ ∀ i ∈ s,
        -u.val*t ≤ i → i ≤ (1-u.val)*t →
        f i ∈ r ∧ |f i-i| ≤ p ∧ log (m i) - log (n (f i)) ≤ δ) :
    let b := capLength T (firstCrossing hm hs hθ u v)
    capLength T (firstCrossing hn hr hθ u v) ≤ min ((b+4*p)*exp (δ/θ)) T := by
  intro b
  have hb : 0 < b := capLength_pos (WithTop.coe_pos.mpr hT) (firstCrossing_pos ..)
  have he : 1 ≤ exp (δ/θ) := one_le_exp_iff.mpr (div_nonneg hδ hθ.le)
  have h₀ : b ≤ b+4*p := le_add_of_nonneg_right (by positivity)
  have h₁ := le_mul_of_one_le_right (hb.trans_le h₀).le he
  rw [capLength_coe]
  refine le_min ?_ (min_le_right _ _)
  by_cases hu : (b+4*p)*exp (δ/θ) < T
  · have hb' := (h₀.trans h₁).trans_lt hu
    have heq : firstCrossing hm hs hθ u v = b := by
      unfold b at hb' ⊢
      rw [capLength_coe] at hb' ⊢
      exact (min_eq_left (lt_of_not_ge (fun h => hb'.not_ge (le_min h le_rfl))).le).symm
    have hc := (firstCrossing_le_iff hm hs hθ u v b).mp heq.le
    have hmass := band_later_mass hm hn u h₁ (h b hb hb' hu)
    refine (min_le_left _ _).trans ((firstCrossing_le_iff hn hr hθ u v _).mpr
      ⟨by positivity,hc.2.trans ?_⟩)
    rw [mul_rpow (by positivity : 0 ≤ b+4*p) (exp_pos _).le,← exp_mul,
      div_mul_cancel₀ _ hθ.ne',← mul_assoc,mul_comm _ (exp δ)]
    have hn' := (hn _ hr).le.trans (mass_le_intervalMass hn hr u (by positivity :
      0 ≤ (b+4*p)*exp (δ/θ)))
    exact (mul_le_mul hmass (rpow_le_rpow hb.le h₀ hθ.le) (rpow_nonneg hb.le _)
      (mul_nonneg (exp_pos _).le hn')).trans_eq (mul_assoc ..)
  exact (min_le_right _ _).trans (not_lt.mp hu)


/-- The lower bound only uses the old count mass and the lower
exponent bound. The two centers may have distinct central labels. -/
theorem band_later_log (hm : ∀ i ∈ s, 0 < m i) (hn : ∀ i ∈ r, 0 < n i)
    (hs : 0 ∈ s) (hr : 0 ∈ r) {L J K ϑ : ℝ} (hθ : 0 < θ) (hϑ : 0 < ϑ)
    (hlo : ϑ/2 ≤ θ) (hL : 0 ≤ L) (hK : 0 < K) (hJ : J + log K ≤ L/2)
    (hmass : ∑ i ∈ s, m i ≤ K) (hT : exp (-(3*L/ϑ)) ≤ T)
    (hp : 0 ≤ p) (hδ : 0 ≤ δ) (u : Bias) {v : ℝ} (hv : v ≤ L+J)
    (h : ∀ t : ℝ, 0 < t → t < T → (t+4*p)*exp (δ/θ) < T →
      ∃ f : ℝ → ℝ, Set.InjOn f (↑(s.filter fun i => -u.val*t ≤ i ∧ i ≤ (1-u.val)*t)) ∧
        ∀ i ∈ s, -u.val*t ≤ i → i ≤ (1-u.val)*t →
          f i ∈ r ∧ |f i-i| ≤ p ∧ log (m i) - log (n (f i)) ≤ δ) :
    log (capLength T (firstCrossing hn hr hθ u v)) -
      log (capLength T (firstCrossing hm hs hθ u v)) ≤ δ/θ + 4*p*exp (3*L/ϑ) := by
  let b := capLength T (firstCrossing hm hs hθ u v)
  have ht := (exp_pos _).trans_le hT
  have hb : exp (-(3*L/ϑ)) ≤ b := by
    refine le_min (le_trans ?_ (firstCrossing_bounds hm hs hθ u v hmass).1) hT
    rw [← log_le_log_iff (exp_pos _) (rpow_pos_of_pos (div_pos (exp_pos _) hK) _),
      log_exp,log_rpow (div_pos (exp_pos _) hK),log_div (exp_pos _).ne' hK.ne',log_exp,
      ← div_eq_inv_mul,le_div_iff₀ hθ,neg_mul,div_mul_eq_mul_div]
    rw [← neg_div,div_le_iff₀ hϑ]
    linarith only [mul_le_mul_of_nonneg_right hJ hϑ.le,
      mul_le_mul_of_nonneg_right hv hϑ.le,mul_le_mul_of_nonneg_left hlo hL]
  have hb' := (exp_pos _).trans_le hb
  have H := band_later_crossing hm hn hs hr hθ ht hp hδ u v h
  have he := log_le_log (capLength_pos (WithTop.coe_pos.mpr ht) (firstCrossing_pos ..))
    (H.trans (min_le_left _ _))
  change log _ ≤ log ((b+4*p)*exp (δ/θ)) at he
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at he
  have h₀ := log_le_sub_one_of_pos (div_pos (show 0 < b+4*p by positivity) hb')
  rw [log_div (by positivity) hb'.ne',add_div,div_self hb'.ne'] at h₀
  have h₁ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*p) (exp_pos _) hb
  rw [exp_neg,div_inv_eq_mul] at h₁
  linarith only [he,h₀,h₁]

end RemovableSingularityLean.Weights
