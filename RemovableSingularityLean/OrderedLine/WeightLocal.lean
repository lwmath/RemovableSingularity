/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightException
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing square roots of weights at nearby atoms

Appendix. The lower bound for the logarithmic
weight may involve the loss of radius. The upper bound is uniform,
which keeps that loss out of the exponential.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}
variable {θmin c D : ℝ}

variable (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty) (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hJ : 0 ≤ J) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)

theorem atomWeight_half_sq (c x : ℝ) :
    (atomWeight hm hθ hT hk hs (c / 2) x) ^ 2 = atomWeight hm hθ hT hk hs c x := by
  unfold atomWeight
  rw [sq, ← exp_add]
  congr 1
  ring

theorem atomWeight_half (c x : ℝ) :
    atomWeight hm hθ hT hk hs (c / 2) x = √(atomWeight hm hθ hT hk hs c x) := by
  rw [← atomWeight_half_sq hm hθ hT hk hs c x,
    sqrt_sq (atomWeight_pos hm hθ hT hk hs _ _).le]

/-- One-sided estimate retaining only the upper bound in the
exponential factor. -/
theorem abs_exp_sub_one_le_mul_exp {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ b) :
    |exp a - 1| ≤ |a| * exp b := by
  rcases le_total a 0 with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr h)), abs_of_nonpos h]
    exact (show -(exp a - 1) ≤ -a by linarith only [add_one_le_exp a]).trans
      (le_mul_of_one_le_right (neg_nonneg.mpr h) (one_le_exp_iff.mpr hb))
  · rw [abs_of_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr h)), abs_of_nonneg h]
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-a)) (exp_pos a).le
    rw [← exp_add, neg_add_cancel, exp_zero] at he
    exact (show exp a - 1 ≤ a * exp a by linarith only [he]).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha) h)

include hne hθ' hp hone in
theorem atomPhi_nearby (hx : x ∈ s) (hy : y ∈ s) (hD : 0 ≤ D)
    (hd : |x - y| ≤ D * symmetricRadius s m θ L x) :
    let R := symmetricRadius s m θ L
    let P := atomPhi hm hθ hT hk hs
    P y - P x ≤ 2 * (J + log 4) + D ∧
    P x - P y ≤ 2 * (J + log 4) + (radiusLoss s hne R θ x + D) := by
  intro R P
  have hr : 0 < R x := symmetricRadius_pos hm hne hθ L x
  have hu : R y ≤ (D + 1) * R x := by
    have hh := (abs_sub_le_iff.mp (symmetricRadius_lipschitz hm hne hθ L x y)).2
    unfold R
    linarith only [hh, hd]
  have hl := log_le_log (symmetricRadius_pos hm hne hθ L y) hu
  rw [log_mul (by positivity : D + 1 ≠ 0) hr.ne'] at hl
  have hl' : log (R y) - log (R x) ≤ D := by
    linarith only [show log (R y) ≤ log (D + 1) + log (R x) from hl,
      log_le_sub_one_of_pos (by positivity : 0 < D + 1)]
  have he : |x - y| / R x ≤ D := (div_le_iff₀ hr).mpr hd
  refine ⟨atomPhi_sub_le hm hθ hθ' hT hk hs hp hone hy hx hD
    ((mul_le_mul_of_nonneg_left hl' hθ.le).trans (mul_le_of_le_one_left hD hθ')), ?_⟩
  refine atomPhi_sub_le hm hθ hθ' hT hk hs hp hone hx hy
    (add_nonneg (radiusLoss_nonneg hne R θ hx) hD) ?_
  change θ * (log (R x) - log (R y)) ≤ _
  linarith only [he, le_radiusLoss hne R θ x hy]

/-- Constant multiplying the linear radius loss. -/
@[expose] noncomputable def nearbyConstant (J D : ℝ) : ℝ :=
  (2 * (J + log 4) + D + 1) * exp (2 * (J + log 4) + D)

theorem nearbyConstant_nonneg (hJ : 0 ≤ J) (hD : 0 ≤ D) : 0 ≤ nearbyConstant J D := by
  have hl := log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  unfold nearbyConstant
  positivity

private theorem abs_half_exp_sub_one {a b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    (ha : a ≤ b) (ha' : -a ≤ b + p) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) :
    |exp (c / 2 * a) - 1| ≤ (b + 1) * exp b * c * (1 + p) := by
  have h : c / 2 * a ≤ b := (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ c / 2)).trans
    (mul_le_of_le_one_left hb (by linarith only [hc']))
  have hh : |a| ≤ b + p := abs_le.mpr ⟨by linarith only [ha'],
    ha.trans (le_add_of_nonneg_right hp)⟩
  refine (abs_exp_sub_one_le_mul_exp hb h).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2)]
  have h₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ c / 2)
  have h₂ : c / 2 * (b + p) ≤ (b + 1) * c * (1 + p) := by
    linarith only [mul_nonneg hc hp, mul_nonneg hc hb, mul_nonneg (mul_nonneg hc hb) hp, hc]
  exact (mul_le_mul_of_nonneg_right (h₁.trans h₂) (exp_pos _).le).trans_eq (by ring)

include hne hθ' hp hone hJ hc hc' in
theorem atomWeight_half_nearby (hx : x ∈ s) (hy : y ∈ s) (hD : 0 ≤ D)
    (hd : |x - y| ≤ D * symmetricRadius s m θ L x) :
    let R := symmetricRadius s m θ L
    let V := atomWeight hm hθ hT hk hs (c / 2)
    |V x - V y| ≤ nearbyConstant J D * c * V x * (1 + radiusLoss s hne R θ x) := by
  intro R V
  let P := atomPhi hm hθ hT hk hs
  have he : |V x - V y| = |exp (c / 2 * (P y - P x)) - 1| * V x := by
    have hh : exp (c / 2 * (P y - P x)) * V x = V y := by
      unfold V atomWeight P
      rw [← exp_add]
      congr 1
      ring
    rw [abs_sub_comm, ← abs_of_pos (show 0 < V x from exp_pos _), ← abs_mul,
      sub_mul, hh, one_mul, abs_of_pos (show 0 < V x from exp_pos _)]
  obtain ⟨hl, hu⟩ := atomPhi_nearby hm hne hθ hθ' hT hk hs hp hone hx hy hD hd
  have hn : 0 ≤ 2 * (J + log 4) + D := by
    have hh := log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    positivity
  have hb : -(P y - P x) ≤ 2 * (J + log 4) + D + radiusLoss s hne R θ x := by
    rw [neg_sub]
    linarith only [show P x - P y ≤ 2 * (J + log 4) + (radiusLoss s hne R θ x + D) from hu]
  rw [he]
  refine (mul_le_mul_of_nonneg_right (abs_half_exp_sub_one hn (radiusLoss_nonneg hne R θ hx)
    hl hb hc hc') (show 0 ≤ V x from (exp_pos _).le)).trans_eq ?_
  unfold nearbyConstant
  ring

end RemovableSingularityLean.OrderedLine
