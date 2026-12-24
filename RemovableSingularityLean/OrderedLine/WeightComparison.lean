/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightRadius
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing biased crossings and truncated logarithms

Appendix. We prove both `l:weightcomp` and `l:comp`.
In the jump case the scale comparison holds throughout the entire
closed interval of partial masses.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}

theorem log_capLength_contraction (hT : 0 < T) (hx : 0 < x) (hy : 0 < y) :
    |log (capLength T x) - log (capLength T y)| ≤ |log x - log y| := by
  cases T using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe b =>
    have hb := WithTop.coe_pos.mp hT
    have he (a : ℝ) (ha : 0 < a) : log (min a b) = min (log a) (log b) := by
      rcases le_total a b with h | h
      · rw [min_eq_left h, min_eq_left (log_le_log ha h)]
      · rw [min_eq_right h, min_eq_right (log_le_log hb h)]
    rw [capLength_coe, capLength_coe, he x hx, he y hy]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s) (hθ : 0 < θ)

include hm hx hθ in
theorem firstCrossing_le_exp_mul (u : Bias) (v w : ℝ) :
    firstCrossing hm hx hθ u v ≤ exp (|v - w| / θ) * firstCrossing hm hx hθ u w := by
  let a := firstCrossing hm hx hθ u w
  let b := exp (|v - w| / θ)
  have ha := (firstCrossing_isLeast hm hx hθ u w).1
  have hb : 1 ≤ b := one_le_exp_iff.mpr (div_nonneg (abs_nonneg _) hθ.le)
  have hab : a ≤ b * a := le_mul_of_one_le_left ha.1.le hb
  refine (firstCrossing_le_iff hm hx hθ u _ _).mpr ⟨ha.1.trans_le hab, ?_⟩
  have he : b ^ θ = exp |v - w| := by
    unfold b
    rw [← exp_mul, div_mul_cancel₀ _ hθ.ne']
  change exp (-v) ≤ intervalMass s m x u (b * a) * (b * a) ^ θ
  rw [mul_rpow (by unfold b; positivity) ha.1.le, he, mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha.2.trans
    (mul_le_mul_of_nonneg_right (monotone_intervalMass hm x u hab)
      (rpow_nonneg ha.1.le _))) (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  linarith only [neg_le_abs (v - w)]

include hm hx hθ in
theorem log_firstCrossing_le (u : Bias) (v w : ℝ) :
    |log (firstCrossing hm hx hθ u v) - log (firstCrossing hm hx hθ u w)| ≤ |v - w| / θ := by
  have he (a b : ℝ) : log (firstCrossing hm hx hθ u a) - log (firstCrossing hm hx hθ u b) ≤
      |a - b| / θ := by
    have h := log_le_log (firstCrossing_pos hm hx hθ u a)
      (firstCrossing_le_exp_mul hm hx hθ u a b)
    rw [log_mul (exp_pos _).ne' (firstCrossing_pos hm hx hθ u b).ne', log_exp] at h
    exact sub_le_iff_le_add.mpr h
  exact abs_sub_le_iff.mpr ⟨he v w, by rw [abs_sub_comm v w]; exact he w v⟩

include hm hx hθ in
theorem log_firstCrossing_radius_le (u : Bias) (L v : ℝ) :
    |log (firstCrossing hm hx hθ u v) - log (symmetricRadius s m θ L x)| ≤
      |v - L| / θ + log 4 := by
  have hp := symmetricRadius_pos hm ⟨_, hx⟩ hθ L x
  obtain ⟨ha, hb⟩ := symmetricRadius_firstCrossing hm hθ hx L u
  refine (abs_sub_le _ (log (firstCrossing hm hx hθ u L)) _).trans
    (add_le_add (log_firstCrossing_le hm hx hθ u v L) ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hp ha)), sub_le_iff_le_add,
    ← log_mul (by norm_num : (4 : ℝ) ≠ 0) hp.ne']
  exact log_le_log (firstCrossing_pos hm hx hθ _ _) hb

variable (hT : 0 < T) (hk : Continuous k)
  (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
  (hp : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)

include hm hx hθ hT hk hs hp hone in
/-- The comparison `l:weightcomp` with the explicit constant `J + log 4`. -/
theorem logAverage_radius_le (hθ' : θ ≤ 1) :
    |logAverage hm hx hθ hT hk hs - L -
      θ * log (capLength T (symmetricRadius s m θ L x))| ≤ J + log 4 := by
  let R := symmetricRadius s m θ L x
  let B := θ * log (capLength T R)
  let F := fun p : Bias × ℝ =>
    θ * (k p.2 * log (capLength T (firstCrossing hm hx hθ p.1 p.2)))
  let G := fun p : Bias × ℝ => k p.2 * B
  have hi : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  have hf : Integrable F (biasMeasure.prod volume) :=
    (integrable_log_firstCrossing hm hx hθ hT hk hs).const_mul θ
  have hg (b : ℝ) : Integrable (fun p : Bias × ℝ => k p.2 * b) (biasMeasure.prod volume) :=
    (hi.mul_const b).comp_snd biasMeasure
  have he (b : ℝ) : (∫ p : Bias × ℝ, k p.2 * b ∂biasMeasure.prod volume) = b := by
    rw [integral_prod _ (hg b)]
    simp only [integral_mul_const, hone, one_mul, integral_const, probReal_univ, one_smul]
  have h : |∫ p, F p - G p ∂biasMeasure.prod volume| ≤ J + log 4 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (hf.sub (hg B)).abs
      (hg (J + log 4)) ?_).trans_eq (he _))
    intro p
    change |F p - G p| ≤ k p.2 * (J + log 4)
    unfold F G B
    by_cases hz : k p.2 = 0
    · simp [hz]
    have hv : |p.2 - L| ≤ J :=
      abs_sub_le_iff.mpr ⟨by linarith only [(hs hz).2], by linarith only [(hs hz).1]⟩
    have hc := (log_capLength_contraction hT (firstCrossing_pos hm hx hθ p.1 p.2)
      (symmetricRadius_pos hm ⟨_, hx⟩ hθ L x)).trans
        (log_firstCrossing_radius_le hm hx hθ p.1 L p.2)
    rw [mul_left_comm θ, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg (hp p.2), abs_of_pos hθ]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc hθ.le).trans ?_) (hp p.2)
    rw [mul_add, mul_div_cancel₀ _ hθ.ne']
    exact add_le_add hv (mul_le_of_le_one_left (log_nonneg (by norm_num)) hθ')
  have hg' : Integrable G (biasMeasure.prod volume) := hg B
  rw [integral_sub hf hg', integral_prod _ hf, show (∫ p, G p ∂biasMeasure.prod volume) = B
    from he _] at h
  unfold F at h
  simp_rw [integral_const_mul] at h
  rw [logAverage, add_sub_cancel_left]
  exact h

include hm hx hθ in
theorem firstCrossing_at_partial_mass (u : Bias) (ht : 0 < t) {M : ℝ} (hM : 0 < M)
    (hM₁ : ∀ a, 0 < a → a < t → intervalMass s m x u a ≤ M)
    (hM₂ : M ≤ intervalMass s m x u t) :
    firstCrossing hm hx hθ u (-log (M * t ^ θ)) = t := by
  refine (firstCrossing_eq_iff hm hx hθ _ _ _).mpr ?_
  rw [neg_neg, exp_log (mul_pos hM (rpow_pos_of_pos ht _))]
  refine ⟨⟨ht, mul_le_mul_of_nonneg_right hM₂ (rpow_nonneg ht.le _)⟩, ?_⟩
  rintro a ⟨ha, he⟩
  by_contra! h
  exact he.not_gt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hM₁ a ha h)
    (rpow_nonneg ha.le _)) (mul_lt_mul_of_pos_left (rpow_lt_rpow ha.le h hθ) hM))

include hm hx hθ in
theorem firstCrossing_at_interior (u : Bias) (ht : 0 < t) :
    firstCrossing hm hx hθ u (-log (intervalMass s m x u t * t ^ θ)) = t :=
  firstCrossing_at_partial_mass hm hx hθ u ht
    ((hm x hx).trans_le (mass_le_intervalMass hm hx u ht.le))
    (fun _ _ ha => monotone_intervalMass hm x u ha.le) le_rfl

include hm hx hθ in
/-- The entry length is the first crossing even if other atoms enter
at that same length. -/
theorem firstCrossing_at_entry (hy : y ∈ s) (hxy : y ≠ x) (u : Bias) {q : ℝ}
    (hq : q ∈ Set.Icc 0 (m y)) :
    firstCrossing hm hx hθ u
      (-log (entryMass s m x y u q * entryTime x y u ^ θ)) = entryTime x y u := by
  have ht := entryTime_pos hxy u
  refine firstCrossing_at_partial_mass hm hx hθ u ht (entryMass_pos hm hx hxy u hq.1) ?_ ?_
  · intro a ha hat
    rw [intervalMass_eq_sum_entries _ _ _ _ ha.le, entryMass]
    refine le_trans ?_ (le_add_of_nonneg_right hq.1)
    refine sum_le_sum_of_subset_of_nonneg ?_ fun z hz _ => (hm z (mem_filter.mp hz).1).le
    intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz, he.trans_lt hat⟩
  · rw [intervalMass_eq_sum_entries _ _ _ _ ht.le, entryMass]
    have hn : y ∉ preceding s x y u := fun h => lt_irrefl _ (mem_filter.mp h).2
    refine (add_le_add_right hq.2 _).trans ?_
    rw [add_comm, ← sum_insert hn]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun z hz _ => (hm z (mem_filter.mp hz).1).le
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_filter.mpr ⟨hy, le_rfl⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.le⟩

/-- Uniform multiplicative comparison factor for the support of the
kernel. Its parameters are the width and the lower exponent bound. -/
@[expose] noncomputable def radiusFactor (J θmin : ℝ) : ℝ :=
  exp (J / θmin + log 4)

theorem one_le_radiusFactor {θmin : ℝ} (hJ : 0 ≤ J) (hmin : 0 < θmin) :
    1 ≤ radiusFactor J θmin :=
  one_le_exp_iff.mpr (add_nonneg (div_nonneg hJ hmin.le) (log_nonneg (by norm_num)))

variable {θmin : ℝ}

include hm hx hθ in
theorem firstCrossing_scale (hmin : 0 < θmin) (hlo : θmin ≤ θ)
    (u : Bias) {v : ℝ} (hv : |v - L| ≤ J) :
    symmetricRadius s m θ L x ≤ radiusFactor J θmin * firstCrossing hm hx hθ u v ∧
    firstCrossing hm hx hθ u v ≤ radiusFactor J θmin * symmetricRadius s m θ L x := by
  have h := (log_firstCrossing_radius_le hm hx hθ u L v).trans
    (add_le_add_left ((div_le_div_of_nonneg_right hv hθ.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hv) hmin hlo)) _)
  have he {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
      (hl : log a - log b ≤ J / θmin + log 4) : a ≤ radiusFactor J θmin * b := by
    rw [radiusFactor, ← log_le_log_iff ha (mul_pos (exp_pos _) hb),
      log_mul (exp_pos _).ne' hb.ne', log_exp]
    exact sub_le_iff_le_add.mp hl
  have ha := firstCrossing_pos hm hx hθ u v
  have hb := symmetricRadius_pos hm ⟨_, hx⟩ hθ L x
  exact ⟨he hb ha (abs_sub_le_iff.mp h).2, he ha hb (abs_sub_le_iff.mp h).1⟩

include hm hx hθ in
/-- Estimate `l:comp` at each contributing interior length. -/
theorem interior_scale (hmin : 0 < θmin) (hlo : θmin ≤ θ) (u : Bias) (ht : 0 < t)
    (hv : |-log (intervalMass s m x u t * t ^ θ) - L| ≤ J) :
    symmetricRadius s m θ L x ≤ radiusFactor J θmin * t ∧
    t ≤ radiusFactor J θmin * symmetricRadius s m θ L x := by
  have h := firstCrossing_scale hm hx hθ hmin hlo u hv
  rw [firstCrossing_at_interior hm hx hθ u ht] at h
  exact h

include hm hx hθ in
/-- Estimate `l:comp` at each contributing entry, including both
endpoints of the interval of partial masses. -/
theorem entry_scale (hmin : 0 < θmin) (hlo : θmin ≤ θ) (hy : y ∈ s)
    (hxy : y ≠ x) (u : Bias) {q : ℝ} (hq : q ∈ Set.Icc 0 (m y))
    (hv : |-log (entryMass s m x y u q * entryTime x y u ^ θ) - L| ≤ J) :
    symmetricRadius s m θ L x ≤ radiusFactor J θmin * entryTime x y u ∧
    entryTime x y u ≤ radiusFactor J θmin * symmetricRadius s m θ L x := by
  have h := firstCrossing_scale hm hx hθ hmin hlo u hv
  rw [firstCrossing_at_entry hm hx hθ hy hxy u hq] at h
  exact h

end RemovableSingularityLean.OrderedLine
