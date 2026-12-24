/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightInteriorKernel
public import RemovableSingularityLean.OrderedLine.WeightLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted columns of the interior average

Squaring the weight discrepancy costs less than one power of the
ratio of radii. The length bound for each entry recovers that power.
The remaining factor is summable by the same packing estimate used
for exceptional centers.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}
variable {θmin c C₀ D : ℝ}

private theorem half_exp_sq_estimate {a b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    (ha : |a| ≤ b + p) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) :
    (exp (c / 2 * a) - 1) ^ 2 ≤ 32 * c ^ 2 * exp (3 * (b + p) / 4) := by
  let v := b + p
  have hv : 0 ≤ v := add_nonneg hb hp
  have he : c / 2 * a ≤ v / 4 := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self a).trans ha)
      (by positivity : 0 ≤ c / 2)).trans ?_
    change c / 2 * v ≤ v / 4
    linarith only [mul_le_mul_of_nonneg_right hc' hv]
  have hi := abs_exp_sub_one_le_mul_exp (by positivity : 0 ≤ v / 4) he
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2)] at hi
  have hu : c / 2 * |a| ≤ c * v :=
    mul_le_mul (by linarith only [hc]) ha (abs_nonneg _) hc
  have hh := pow_le_pow_left₀ (abs_nonneg _)
    (hi.trans (mul_le_mul_of_nonneg_right hu (exp_pos _).le)) 2
  rw [sq_abs, mul_pow, mul_pow, sq (exp _), ← exp_add] at hh
  have hx := pow_div_factorial_le_exp (v / 4) (by positivity) 2
  norm_num [Nat.factorial] at hx
  have h : v ^ 2 ≤ 32 * exp (v / 4) := by linarith only [hx]
  refine hh.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc, mul_assoc (c ^ 2 * 32), ← exp_add,
    show v / 4 + (v / 4 + v / 4) = 3 * (b + p) / 4 by unfold v; ring]
  ring

private theorem radius_exp_sq_estimate {a b d u : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hd : d ≤ D) (hu : -D ≤ u) (ha : |a| ≤ b + max u 0) (hc : 0 ≤ c)
    (hc' : c ≤ 1 / 2) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    exp (-u) * (exp (c / 2 * a) - 1) ^ 2 ≤ 32 * c ^ 2 *
      (exp (b + 2 * D) * (exp (-(θ / 4) * u) * exp (-(d / 4)))) := by
  have hh := half_exp_sq_estimate hb (le_max_right _ _) ha hc hc'
  refine (mul_le_mul_of_nonneg_left hh (exp_pos (-u)).le).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  rcases le_total u 0 with h | h
  · rw [max_eq_right h]
    linarith only [hu, hd, hb, hD, mul_nonpos_of_nonneg_of_nonpos hθ.le h]
  · rw [max_eq_left h]
    linarith only [hd, hb, hD, mul_le_mul_of_nonneg_right hθ' h]

variable (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty) (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hJ : 0 ≤ J) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)
variable (hmin : 0 < θmin) (hlo : θmin ≤ θ) (hK : ∀ v, k v ≤ C₀ / J)

include hne hθ' hp hone hJ hc hc' in
theorem atomWeight_half_interior (hx : x ∈ s) (hy : y ∈ s) (hD : 0 ≤ D)
    (hd : |x - y| ≤ D * symmetricRadius s m θ L x) :
    let R := symmetricRadius s m θ L
    let V := atomWeight hm hθ hT hk hs (c / 2)
    let W := atomWeight hm hθ hT hk hs c
    let b := 2 * (J + log 4) + D
    exp (L + θ * log (R x)) * (R y / R x) * (V x - V y) ^ 2 ≤
      32 * c ^ 2 * exp (b + 2 * D) * W y * packingKernel R θ L y x := by
  intro R V W b
  let u := log (R x) - log (R y)
  let a := atomPhi hm hθ hT hk hs x - atomPhi hm hθ hT hk hs y
  have hr (z : ℝ) : 0 < R z := symmetricRadius_pos hm hne hθ L z
  have hlog : -D ≤ u := by
    have hh := (abs_sub_le_iff.mp (symmetricRadius_lipschitz hm hne hθ L x y)).2
    have hu : R y ≤ (D + 1) * R x := by unfold R; linarith only [hh, hd]
    have hl := log_le_log (hr y) hu
    rw [log_mul (by positivity : D + 1 ≠ 0) (hr x).ne'] at hl
    unfold u
    linarith only [hl, log_le_sub_one_of_pos (by positivity : 0 < D + 1)]
  have hb : 0 ≤ b := by
    have hh := log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    unfold b
    positivity
  have hh : θ * u ≤ max u 0 := by
    rcases le_total u 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hθ.le h).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left h hθ').trans (le_max_left _ _)
  have ha : |a| ≤ b + max u 0 := by
    have hu : a ≤ 2 * (J + log 4) + max u 0 :=
      atomPhi_sub_le hm hθ hθ' hT hk hs hp hone hx hy (le_max_right _ _) hh
    have hl : -a ≤ b := by
      unfold a
      rw [neg_sub]
      exact (atomPhi_nearby hm hne hθ hθ' hT hk hs hp hone hx hy hD hd).1
    exact abs_le.mpr ⟨by linarith only [hl, le_max_right u 0],
      by unfold b; linarith only [hu, hD]⟩
  have hv : V x - V y = (exp (c / 2 * a) - 1) * V y := by
    unfold V atomWeight a
    rw [sub_mul, one_mul, ← exp_add]
    ring_nf
  have hq : R y / R x = exp (-u) := by
    have hu : -u = log (R y / R x) := by
      rw [log_div (hr y).ne' (hr x).ne']
      unfold u
      ring
    rw [hu, exp_log (div_pos (hr y) (hr x))]
  have he := radius_exp_sq_estimate hb hD ((div_le_iff₀ (hr x)).mpr hd) hlog ha hc hc' hθ hθ'
  rw [hv, mul_pow, show V y ^ 2 = W y from atomWeight_half_sq hm hθ hT hk hs c y, hq]
  refine le_trans (b := (exp (L + θ * log (R x)) * W y) *
      (exp (-u) * (exp (c / 2 * a) - 1) ^ 2)) (le_of_eq (by ring)) ?_
  refine (mul_le_mul_of_nonneg_left he
    (mul_nonneg (exp_pos _).le (show 0 ≤ W y from (exp_pos _).le))).trans_eq ?_
  rw [packingKernel, spatialFactor, show |x - y| / (4 * R x) = |x - y| / R x / 4 by
    rw [div_mul_eq_div_div_swap], sub_eq_add_neg (L + θ * log (R x)),
    exp_add (L + θ * log (R x))]
  unfold u
  ring

/-- Coefficient for each weighted matrix entry. -/
@[expose] noncomputable def interiorEntryConstant (C₀ J D : ℝ) : ℝ :=
  D ^ 2 * (C₀ / J) * exp J * 32 * exp (2 * (J + log 4) + D + 2 * D)

/-- Squared norm coefficient in the weighted commutator estimate. -/
@[expose] noncomputable def interiorColumnConstant (C₀ J θmin : ℝ) : ℝ :=
  let D := radiusFactor J θmin
  interiorEntryConstant C₀ J D * (scaleConstant θmin * (D + 1))

theorem interiorEntryConstant_nonneg (hK : 0 ≤ C₀ / J) (D : ℝ) :
    0 ≤ interiorEntryConstant C₀ J D := by unfold interiorEntryConstant; positivity

include hm hne hθ hθ' in
theorem sum_packingKernel_near (hmin : 0 < θmin) (hlo : θmin ≤ θ)
    (L y : ℝ) (hD : 0 ≤ D) :
    let R := symmetricRadius s m θ L
    (∑ x ∈ s with |x - y| ≤ D * R x, m x * packingKernel R θ L y x) ≤
      scaleConstant θmin * (D + 1) := by
  intro R
  let A := s.filter (fun x => |x - y| ≤ D * R x)
  have hy : 0 < R y := symmetricRadius_pos hm hne hθ L y
  have hd : 0 < D + 1 := by positivity
  have hr (x : ℝ) (hx : x ∈ A) : R y / (D + 1) ≤ R x := by
    rw [div_le_iff₀' hd]
    have hh := (abs_sub_le_iff.mp (symmetricRadius_lipschitz hm hne hθ L x y)).2
    have he : |x - y| ≤ D * R x := (mem_filter.mp hx).2
    unfold R at he ⊢
    linarith only [hh, he]
  refine (sum_packingKernel_geometric hm hne hθ hθ' hmin hlo y A (filter_subset _ _) _
    (div_pos hy hd) hr).trans (mul_le_mul_of_nonneg_left ?_ (scaleConstant_pos hmin).le)
  change exp (-(θ / 4) * (log (R y / (D + 1)) - log (R y))) ≤ D + 1
  rw [← le_log_iff_exp_le hd, log_div hy.ne' hd.ne']
  linarith only [mul_le_mul_of_nonneg_right (show θ ≤ 4 by linarith only [hθ'])
    (log_nonneg (le_add_of_nonneg_left hD))]

include hne hθ' hp hone hJ hc hc' hmin hlo hK in
theorem interiorMatrix_weighted_column (hy : y ∈ s) :
    let V := atomWeight hm hθ hT hk hs (c / 2)
    let W := atomWeight hm hθ hT hk hs c
    (∑ x ∈ s, m x * (interiorMatrix s m k θ T x y * (V x - V y) ^ 2)) ≤
      interiorColumnConstant C₀ J θmin * c ^ 2 * (m y * W y) := by
  intro V W
  let R := symmetricRadius s m θ L
  let D := radiusFactor J θmin
  let K := packingKernel R θ L y
  let C := interiorEntryConstant C₀ J D
  let A := s.filter (fun x => |x - y| ≤ D * R x)
  let F := fun x => interiorMatrix s m k θ T x y * (V x - V y) ^ 2
  have hd : 0 ≤ D := (exp_pos _).le
  have hK' : 0 ≤ C₀ / J := (hp 0).trans (hK 0)
  have hC : 0 ≤ C := interiorEntryConstant_nonneg hK' D
  have hM : 0 ≤ m y * W y := mul_nonneg (hm y hy).le (exp_pos _).le
  have hsum : (∑ x ∈ s, m x * F x) ≤
      C * c ^ 2 * (m y * W y) * ∑ x ∈ A, m x * K x := by
    unfold A
    rw [sum_filter, mul_sum]
    refine sum_le_sum fun x hx => ?_
    have hi := interiorMatrix_le hm hx hy hθ hθ' hmin hlo hk hs hp hJ hK T
    let B := interiorDensityBound C₀ J D θ L (R x)
    change interiorMatrix s m k θ T x y ≤
      if |x - y| ≤ D * R x then D * R y * (B * m y) else 0 at hi
    by_cases h : |x - y| ≤ D * R x
    · rw [ite_eq_left h] at hi ⊢
      have hh := atomWeight_half_interior hm hne hθ hθ' hT hk hs hp hone hJ hc hc' hx hy hd h
      let Q := m x * m y * (D ^ 2 * (C₀ / J) * exp J)
      have hQ : 0 ≤ Q := by
        have hx' := hm x hx
        have hy' := hm y hy
        unfold Q
        positivity
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (sq_nonneg (V x - V y)))
        (hm x hx).le).trans ?_
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hh hQ).trans_eq ?_)
      · unfold Q B interiorDensityBound V R
        rw [show L + J + θ * log (symmetricRadius s m θ L x) =
          J + (L + θ * log (symmetricRadius s m θ L x)) by ring, exp_add J]
        ring
      · unfold Q C K W R interiorEntryConstant
        ring
    · rw [ite_eq_right h] at hi ⊢
      rw [mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hm x hx).le
        (mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _))
  refine hsum.trans ((mul_le_mul_of_nonneg_left (sum_packingKernel_near hm hne hθ hθ'
    hmin hlo L y hd) (by positivity : 0 ≤ C * c ^ 2 * (m y * W y))).trans_eq ?_)
  unfold interiorColumnConstant C D
  ring

end RemovableSingularityLean.OrderedLine
