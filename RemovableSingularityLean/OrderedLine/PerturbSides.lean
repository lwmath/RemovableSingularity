/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbTranslation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cost of lowering a terminal length

An interval of length `exp (-δ) * T` still contains the right-hand
part for bias `u + δ` and the left-hand part for bias `u - δ`. Each
part includes half of the central mass and is extended to all real
biases by retaining that half when its radius is negative.
-/

public section

open Finset MeasureTheory Real Filter

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x θ T d L J w δ : ℝ}

/-- The admitted mass on the side specified by the sign `e`, with
half of the central atom kept even for a negative requested radius. -/
@[expose] noncomputable def terminalSide (s : Finset ℝ) (m : ℝ → ℝ) (x e r : ℝ) : ℝ :=
  m x / 2 + ∑ y ∈ s with 0 < e * (y - x) ∧ e * (y - x) ≤ r, m y

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s)

include hm hx in
theorem terminalSide_pos (e r : ℝ) : 0 < terminalSide s m x e r :=
  add_pos_of_pos_of_nonneg (half_pos (hm x hx))
    (sum_nonneg fun z hz => (hm z (mem_filter.mp hz).1).le)

include hm in
theorem monotone_terminalSide (x e : ℝ) : Monotone (terminalSide s m x e) := by
  intro r t hrt
  unfold terminalSide
  refine add_le_add_right (sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ =>
    (hm y (mem_filter.mp hy).1).le) _
  intro y hy
  obtain ⟨hy, h, h'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy, h, h'.trans hrt⟩

include hx in
theorem intervalMass_eq_terminalSides (m : ℝ → ℝ) (u : Bias) (ht : 0 ≤ T) :
    intervalMass s m x u T =
      terminalSide s m x 1 ((1 - (u : ℝ)) * T) + terminalSide s m x (-1) ((u : ℝ) * T) := by
  have he (y : ℝ) :
      (if entryTime x y u ≤ T then m y else 0) = (if x = y then m y else 0) +
        (if 0 < 1 * (y - x) ∧ 1 * (y - x) ≤ (1 - (u : ℝ)) * T then m y else 0) +
        (if 0 < -1 * (y - x) ∧ -1 * (y - x) ≤ (u : ℝ) * T then m y else 0) := by
    rcases lt_trichotomy y x with h | h | h
    · simp [entryTime, h.not_gt, h.ne', div_le_iff₀' (bias_pos u), h, sub_pos]
    · subst y
      simp [ht]
    · simp [entryTime, h, h.ne, div_le_iff₀' (sub_pos.mpr (bias_lt_one u)), h.not_gt, sub_pos]
  rw [intervalMass_eq_sum_entries _ _ _ _ ht, sum_filter]
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left hx]
  simp only [terminalSide, sum_filter]
  ring

private theorem shortened_radius_le (hδ : 0 ≤ δ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ht : 0 ≤ T) : (v - δ) * T ≤ v * (exp (-δ) * T) := by
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ht
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-δ)) hv
  linarith only [he, mul_le_of_le_one_left hδ hv']

include hm hx in
theorem shortened_sides_le_intervalMass (hδ : 0 ≤ δ) (u : Bias) (ht : 0 ≤ T) :
    terminalSide s m x 1 ((1 - ((u : ℝ) + δ)) * T) +
      terminalSide s m x (-1) (((u : ℝ) + -δ) * T) ≤
        intervalMass s m x u (exp (-δ) * T) := by
  rw [intervalMass_eq_terminalSides hx m u (mul_nonneg (exp_pos _).le ht), ← sub_sub,
    ← sub_eq_add_neg]
  exact add_le_add
    (monotone_terminalSide hm x 1 (shortened_radius_le hδ
      (sub_nonneg.mpr (bias_lt_one u).le) (sub_le_self _ (bias_pos u).le) ht))
    (monotone_terminalSide hm x (-1) (shortened_radius_le hδ
      (bias_pos u).le (bias_lt_one u).le ht))

theorem integrable_residualMass_finite (s : Finset ℝ) (m : ℝ → ℝ) (x θ T : ℝ)
    (hi : Integrable k) (hp : ∀ v, 0 ≤ k v) :
    Integrable (residualMass s m k θ T x) biasMeasure := by
  have hσ : Measurable (fun u : Bias => intervalMass s m x u T) := by
    simp only [intervalMass, sum_filter]
    refine Finset.measurable_fun_sum _ fun y _ => Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le (measurable_const.sub (measurable_subtype_coe.mul measurable_const))
      measurable_const).inter (measurableSet_le measurable_const
        (measurable_const.add ((measurable_const.sub measurable_subtype_coe).mul measurable_const)))
  have he (v : ℝ) : 0 ≤ cumulative k v := integral_nonneg hp
  refine (integrable_const (∫ v, k v)).mono'
    ((monotone_cumulative hi hp).measurable.comp
      (hσ.mul measurable_const).log.neg).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [residualMass_coe, Real.norm_of_nonneg (he _)]
  exact setIntegral_le_integral hi (Eventually.of_forall hp)

variable {s' : Finset ℝ} {n : ℝ → ℝ} {x' : ℝ}
  (hn : ∀ z ∈ s', 0 < n z) (hx' : x' ∈ s')
  (hk : Continuous k) (hi : Integrable k) (hp : ∀ v, 0 ≤ k v)
  (hs : ∀ v, k v ≠ 0 → v ∈ Set.Icc (L - J) (L + J)) (hb : ∀ v, k v ≤ w)

include hm hx hn hx' hk hi hp hs hb in
/-- Comparison of terminal averages under a one-sided inclusion of
the labels with bounded mass loss. -/
theorem integral_residualMass_le_of_shortening (θ : ℝ) (ht : 0 < T) (hδ : 0 ≤ δ)
    (hw : 0 ≤ w) (hJ : 0 ≤ J)
    (hcomp : ∀ u : Bias, intervalMass s m x u (exp (-δ) * T) ≤
      exp δ * intervalMass s' n x' u T) :
    (∫ u, residualMass s' n k θ T x' u ∂biasMeasure) -
      (∫ u, residualMass s m k θ T x u ∂biasMeasure) ≤
        (w + 8 * (w * (1 + 2 * J))) * δ := by
  let d := T ^ θ
  let A := fun u : ℝ => terminalSide s m x 1 ((1 - u) * T)
  let B := fun u : ℝ => terminalSide s m x (-1) (u * T)
  let P := residualProfile L J d w
  let F := fun u : Bias => P (A u) - P (A ((u : ℝ) + δ))
  let G := fun u : Bias => P (B u) - P (B ((u : ℝ) + -δ))
  have hd : 0 < d := rpow_pos_of_pos ht θ
  have hA : Antitone A := fun _ _ h => monotone_terminalSide hm x 1
    (mul_le_mul_of_nonneg_right (sub_le_sub_left h _) ht.le)
  have hB : Monotone B := fun _ _ h => monotone_terminalSide hm x (-1)
    (mul_le_mul_of_nonneg_right h ht.le)
  have hA' (z : ℝ) : 0 < A z := terminalSide_pos hm hx _ _
  have hB' (z : ℝ) : 0 < B z := terminalSide_pos hm hx _ _
  obtain ⟨hf, hf'⟩ := integral_residualProfile_shift_le hd hw hJ L δ (Or.inr hA)
  obtain ⟨hg, hg'⟩ := integral_residualProfile_shift_le hd hw hJ L (-δ) (Or.inl hB)
  have hle (u : Bias) : residualMass s' n k θ T x' u - residualMass s m k θ T x u ≤
      w * δ + F u + G u := by
    let a := A ((u : ℝ) + δ)
    let b := B ((u : ℝ) + -δ)
    have ha : a ≤ A u := hA (le_add_of_nonneg_right hδ)
    have hb' : b ≤ B u := hB (add_le_of_nonpos_right (neg_nonpos.mpr hδ))
    have hcomp' : a + b ≤ exp δ * intervalMass s' n x' u T :=
      (shortened_sides_le_intervalMass hm hx hδ u ht.le).trans (hcomp u)
    have h₀ := cumulative_mass_perturb hi hp hb hd hδ (add_pos (hA' _) (hB' _))
      ((hn _ hx').trans_le (mass_le_intervalMass hn hx' u ht.le)) hcomp'
    have h₁ := cumulative_loss_le_residualProfile hk hi hd hw hs hb (hA' _) ha
      (show 0 ≤ b from (hB' _).le)
    have h₂ := cumulative_loss_le_residualProfile hk hi hd hw hs hb (hB' _) hb' (hA' u).le
    rw [add_comm b, add_comm (B u)] at h₂
    rw [residualMass_coe, residualMass_coe, intervalMass_eq_terminalSides hx m u ht.le]
    change cumulative k (-log (intervalMass s' n x' u T * d)) -
      cumulative k (-log ((A u + B u) * d)) ≤ w * δ +
      (P (A u) - P a) + (P (B u) - P b)
    refine le_trans (le_of_eq ?_) (add_le_add (add_le_add h₀ h₁) h₂)
    ring
  have h₁ := integrable_residualMass_finite s' n x' θ T hi hp
  have h₂ := integrable_residualMass_finite s m x θ T hi hp
  have h := integral_mono (h₁.sub h₂) (((integrable_const (w * δ)).add hf).add hg) hle
  rw [integral_sub' h₁ h₂, integral_add' ((integrable_const _).add hf) hg,
    integral_add' (integrable_const _) hf, integral_const, probReal_univ, one_smul] at h
  rw [abs_of_nonneg hδ] at hf'
  rw [abs_neg, abs_of_nonneg hδ] at hg'
  exact h.trans ((add_le_add (add_le_add_right hf' _) hg').trans_eq (by ring))

end RemovableSingularityLean.OrderedLine
