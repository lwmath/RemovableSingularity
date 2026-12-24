/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.KernelComparison
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity of the interior quadratic form up to variation

Appendix. Push each atom's contribution to its endpoint
on the real line. The signed slopes are `1-u` and `-u`. At each endpoint
the finite quadratic estimates apply to the half-mass convention.
-/

public section

open Finset MeasureTheory Real Filter
open scoped InnerProductSpace

namespace RemovableSingularityLean.OrderedLine

private noncomputable def pushDensity (T : WithTop ℝ) (x a : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (lengthRange T).indicator f ((z - x) / a) / |a|

private theorem integral_pushDensity {T : WithTop ℝ} (x : ℝ) {a : ℝ} (ha : a ≠ 0)
    {f : ℝ → ℝ} (hi : IntegrableOn f (lengthRange T)) :
    Integrable (pushDensity T x a f) ∧
      (∫ z, pushDensity T x a f z) = ∫ t in lengthRange T, f t := by
  let L (t : ℝ) := x + a * t
  let S := lengthRange T
  have hs : MeasurableSet S := measurableSet_lengthRange T
  have hd : ∀ t ∈ S, HasDerivWithinAt L a S t := by
    intro t _
    have h := ((hasDerivAt_id' t).const_mul a).const_add x
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  have hinj : Set.InjOn L S :=
    fun _ _ _ _ he => mul_left_cancel₀ ha (add_left_cancel he)
  have he : Set.EqOn (fun t => |a| • pushDensity T x a f (L t)) f S := by
    intro t ht
    dsimp only [pushDensity, L]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha, Set.indicator_of_mem ht,
      smul_eq_mul, mul_div_cancel₀ _ (abs_ne_zero.mpr ha)]
  have hz : ∀ z ∉ L '' S, pushDensity T x a f z = 0 := by
    intro z h
    have hn : (z - x) / a ∉ S := fun hz =>
      h ⟨_, hz, by dsimp only [L]; rw [mul_div_cancel₀ _ ha, add_sub_cancel]⟩
    rw [pushDensity, Set.indicator_of_notMem hn, zero_div]
  constructor
  · rw [← integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.mpr hz),
      integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hinj]
    exact hi.congr_fun he.symm hs
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      integral_image_eq_integral_abs_deriv_smul hs hd hinj, setIntegral_congr_fun hs he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Finset ℝ} {m k : ℝ → ℝ} {x θ : ℝ}

private noncomputable def halfField (P : ℝ → Prop) [DecidablePred P]
    (x : ℝ) (Z : ℝ → E) (y : ℝ) : E :=
  (if y = x then (1 / 2 : ℝ) • Z x else 0) + (if P y then Z y else 0)

private theorem halfField_sum {P : ℝ → Prop} [DecidablePred P]
    (hx : x ∈ s) (m : ℝ → ℝ) (Z : ℝ → E) (u : Bias) {t : ℝ} (ht : 0 < t) :
    (∑ y ∈ s with x - (u : ℝ) * t ≤ y ∧ y ≤ x + (1 - (u : ℝ)) * t,
      m y • halfField P x Z y) =
      (1 / 2 : ℝ) • (m x • Z x) +
        ∑ y ∈ s with (x - (u : ℝ) * t ≤ y ∧ y ≤ x + (1 - (u : ℝ)) * t) ∧ P y, m y • Z y := by
  have hmem : x ∈ s.filter (fun y => x - (u : ℝ) * t ≤ y ∧ y ≤ x + (1 - (u : ℝ)) * t) :=
    mem_filter.mpr ⟨hx, sub_le_self _ (mul_nonneg (bias_pos u).le ht.le),
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (bias_lt_one u).le) ht.le)⟩
  simp only [halfField, smul_add, smul_ite, smul_zero, sum_add_distrib]
  rw [sum_ite_eq', ite_eq_left hmem, ← sum_filter, filter_filter, smul_comm (m x)]

private theorem halfField_add (x : ℝ) (Z : ℝ → E) (y : ℝ) :
    halfField (x < ·) x Z y + halfField (· < x) x Z y = Z y := by
  rcases lt_trichotomy y x with h | h | h
  · simp only [halfField, h.ne, h.not_gt, h, ite_false, ite_true, zero_add]
  · subst y
    simp only [halfField, ite_true, lt_self_iff_false, ite_false, add_zero, ← add_smul]
    norm_num
  · simp only [halfField, h.ne', h.not_gt, h, ite_false, ite_true, zero_add, add_zero]

private noncomputable def contribution (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (u : Bias) (Z W : ℝ → E) (x t : ℝ) : ℝ :=
  ⟪m x • Z x, interiorIntegrand s m k θ W x u t⟫_ℝ

private theorem right_push (hx : x ∈ s) (m k : ℝ → ℝ) (θ : ℝ) (T : WithTop ℝ)
    (u : Bias) (Z : ℝ → E) (z : ℝ) :
    let a := 1 - (u : ℝ)
    let t := (z - x) / a
    let σ := ∑ y ∈ s with x - (u : ℝ) * t ≤ y ∧ y ≤ z, m y
    let p := if (t : WithTop ℝ) < T then k (-log (σ * t ^ θ)) / ((z - x) * σ) else 0
    let v := fun y => m y • Z y
    pushDensity T x a (contribution s m k θ u Z (halfField (x < ·) x Z) x) z =
      if x < z then p * ⟪v x, (1 / 2 : ℝ) • v x +
        ∑ y ∈ s with x < y ∧ y ≤ z, v y⟫_ℝ else 0 := by
  intro a t σ p v
  have ha : 0 < a := sub_pos.mpr (bias_lt_one u)
  have he : x + (1 - (u : ℝ)) * t = z := by
    change x + a * ((z - x) / a) = z
    rw [mul_div_cancel₀ _ ha.ne', add_sub_cancel]
  rw [pushDensity]
  by_cases h : x < z
  · rw [ite_eq_left h]
    have ht : 0 < t := div_pos (sub_pos.mpr h) ha
    by_cases hcut : (t : WithTop ℝ) < T
    · have hσ : intervalMass s m x u t = σ := by rw [intervalMass, he]
      have hfi : (s.filter fun y => (x - (u : ℝ) * t ≤ y ∧ y ≤ z) ∧ x < y) =
          s.filter fun y => x < y ∧ y ≤ z := by
        refine filter_congr fun y _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ?_⟩
        exact ⟨⟨(sub_le_self _ (mul_nonneg (bias_pos u).le ht.le)).trans h.1.le, h.2⟩, h.1⟩
      rw [Set.indicator_of_mem (show t ∈ lengthRange T from ⟨ht, hcut⟩),
        contribution, interiorIntegrand, real_inner_smul_right,
        halfField_sum hx m Z u ht, hσ, he, hfi, abs_of_pos ha]
      dsimp only [p, v]
      rw [ite_eq_left hcut, mul_div_right_comm, div_div, mul_assoc σ t a]
      dsimp only [t]
      rw [div_mul_cancel₀ _ ha.ne', mul_comm σ (_ - _)]
    · rw [Set.indicator_of_notMem (show t ∉ lengthRange T from fun ht => hcut ht.2)]
      dsimp only [p]
      rw [ite_eq_right hcut, zero_mul, zero_div]
  · have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) ha.le
    rw [ite_eq_right h, Set.indicator_of_notMem
      (show t ∉ lengthRange T from fun ht' => ht.not_gt ht'.1), zero_div]

private theorem left_push (hx : x ∈ s) (m k : ℝ → ℝ) (θ : ℝ) (T : WithTop ℝ)
    (u : Bias) (Z : ℝ → E) (z : ℝ) :
    let a := (u : ℝ)
    let t := (x - z) / a
    let σ := ∑ y ∈ s with z ≤ y ∧ y ≤ x + (1 - (u : ℝ)) * t, m y
    let p := if (t : WithTop ℝ) < T then k (-log (σ * t ^ θ)) / ((x - z) * σ) else 0
    let v := fun y => m y • Z y
    pushDensity T x (-a) (contribution s m k θ u Z (halfField (· < x) x Z) x) z =
      if z < x then p * ⟪v x, (1 / 2 : ℝ) • v x +
        ∑ y ∈ s with z ≤ y ∧ y < x, v y⟫_ℝ else 0 := by
  intro a t σ p v
  have ha : 0 < a := bias_pos u
  have he : x - (u : ℝ) * t = z := by
    change x - a * ((x - z) / a) = z
    rw [mul_div_cancel₀ _ ha.ne', sub_sub_cancel]
  rw [pushDensity, div_neg, ← neg_div, neg_sub, abs_neg]
  by_cases h : z < x
  · rw [ite_eq_left h]
    have ht : 0 < t := div_pos (sub_pos.mpr h) ha
    by_cases hcut : (t : WithTop ℝ) < T
    · have hσ : intervalMass s m x u t = σ := by rw [intervalMass, he]
      have hfi : (s.filter fun y => (z ≤ y ∧ y ≤ x + (1 - (u : ℝ)) * t) ∧ y < x) =
          s.filter fun y => z ≤ y ∧ y < x := by
        refine filter_congr fun y _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ?_⟩
        exact ⟨⟨h.1, h.2.le.trans (le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.mpr (bias_lt_one u).le) ht.le))⟩, h.2⟩
      rw [Set.indicator_of_mem (show t ∈ lengthRange T from ⟨ht, hcut⟩),
        contribution, interiorIntegrand, real_inner_smul_right,
        halfField_sum hx m Z u ht, hσ, he, hfi, abs_of_pos ha]
      dsimp only [p, v]
      rw [ite_eq_left hcut, mul_div_right_comm, div_div, mul_assoc σ t a]
      dsimp only [t]
      rw [div_mul_cancel₀ _ ha.ne', mul_comm σ (_ - _)]
    · rw [Set.indicator_of_notMem (show t ∉ lengthRange T from fun ht => hcut ht.2)]
      dsimp only [p]
      rw [ite_eq_right hcut, zero_mul, zero_div]
  · have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) ha.le
    rw [ite_eq_right h, Set.indicator_of_notMem
      (show t ∉ lengthRange T from fun ht' => ht.not_gt ht'.1), zero_div]

variable (hm : ∀ y ∈ s, 0 < m y) (hθ : 0 < θ)

include hm hθ in
private theorem integral_contribution (hx : x ∈ s) (T : WithTop ℝ)
    (hk : Measurable k) (hi : Integrable k) (Z W : ℝ → E) [CompleteSpace E]
    (u : Bias) :
    IntegrableOn (contribution s m k θ u Z W x) (lengthRange T) ∧
      (∫ t in lengthRange T, contribution s m k θ u Z W x t) =
        ⟪m x • Z x, ∫ t in lengthRange T, interiorIntegrand s m k θ W x u t⟫_ℝ := by
  have h := (integrable_interiorIntegrand_of_integrable hm hx hθ T hk hi W).2 u
  exact ⟨Integrable.const_inner _ h, integral_inner h _⟩

private theorem split_contribution (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (u : Bias) (Z : ℝ → E) (x t : ℝ) :
    contribution s m k θ u Z Z x t =
      contribution s m k θ u Z (halfField (x < ·) x Z) x t +
      contribution s m k θ u Z (halfField (· < x) x Z) x t := by
  unfold contribution interiorIntegrand
  rw [← inner_add_right, ← smul_add, ← sum_add_distrib]
  simp only [← smul_add, halfField_add]

include hm hθ in
private theorem fixed_bias_nonneg [CompleteSpace E] (T : WithTop ℝ)
    (hp : ∀ v, 0 ≤ k v) (hb : BddAbove (Set.range k))
    (hi : Integrable (kernelEnvelope k)) (hθ₁ : θ ≤ 1) (Z : ℝ → E) (u : Bias) :
    0 ≤ θ * ∑ x ∈ s, ⟪m x • Z x,
      ∫ t in lengthRange T, interiorIntegrand s m (kernelEnvelope k) θ Z x u t⟫_ℝ := by
  let K := kernelEnvelope k
  let R (x : ℝ) := contribution s m K θ u Z (halfField (x < ·) x Z) x
  let L (x : ℝ) := contribution s m K θ u Z (halfField (· < x) x Z) x
  let F (x : ℝ) := pushDensity T x (1 - (u : ℝ)) (R x)
  let G (x : ℝ) := pushDensity T x (-(u : ℝ)) (L x)
  have hc {x : ℝ} (hx : x ∈ s) (W : ℝ → E) (u : Bias) :=
    integral_contribution hm hθ hx T (measurable_kernelEnvelope hp hb) hi Z W u
  have hr (x : ℝ) (hx : x ∈ s) : IntegrableOn (R x) (lengthRange T) :=
    (hc hx (halfField (x < ·) x Z) u).1
  have hl (x : ℝ) (hx : x ∈ s) : IntegrableOn (L x) (lengthRange T) :=
    (hc hx (halfField (· < x) x Z) u).1
  have hf (x : ℝ) (hx : x ∈ s) := integral_pushDensity x
    (sub_pos.mpr (bias_lt_one u)).ne' (hr x hx)
  have hg (x : ℝ) (hx : x ∈ s) := integral_pushDensity x
    (neg_ne_zero.mpr (bias_pos u).ne') (hl x hx)
  have he (x : ℝ) (hx : x ∈ s) :
      ⟪m x • Z x, ∫ t in lengthRange T, interiorIntegrand s m K θ Z x u t⟫_ℝ =
      ∫ z, F x z + G x z := by
    rw [← (hc hx Z u).2, integral_add (hf x hx).1 (hg x hx).1,
      (hf x hx).2, (hg x hx).2, ← integral_add (hr x hx) (hl x hx)]
    exact integral_congr_ae (Eventually.of_forall (split_contribution s m K θ u Z x))
  rw [sum_congr rfl he, ← integral_finsetSum s (f := fun x z => F x z + G x z)
    (fun x hx => (hf x hx).1.add (hg x hx).1), ← integral_const_mul]
  have hae : ∀ᵐ z : ℝ, z ∉ s := by
    rw [ae_iff]
    simp only [not_not]
    exact s.finite_toSet.measure_zero volume
  refine integral_nonneg_of_ae (hae.mono fun z hz => ?_)
  dsimp only [Pi.zero_apply]
  rw [sum_add_distrib, mul_add]
  apply add_nonneg
  · have h := right_quadratic_nonneg s m Z hm hp hb hθ hθ₁ (bias_pos u).le (bias_lt_one u) T z hz
    dsimp only at h
    rw [sum_filter] at h
    refine h.trans_eq (congrArg (θ * ·) (sum_congr rfl fun x hx => ?_))
    exact (right_push hx m K θ T u Z z).symm
  · have h := left_quadratic_nonneg s m Z hm hp hb hθ hθ₁ (bias_pos u) (bias_lt_one u).le T z hz
    dsimp only at h
    rw [sum_filter] at h
    refine h.trans_eq (congrArg (θ * ·) (sum_congr rfl fun x hx => ?_))
    exact (left_push hx m K θ T u Z z).symm

include hm hθ in
/-- Nonnegativity after replacing the kernel by its weighted running
supremum (the appendix), integrated over both endpoints and biases. -/
theorem quadratic_kernelEnvelope_nonneg [CompleteSpace E] (T : WithTop ℝ)
    (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k) (hp : ∀ v, 0 ≤ k v)
    (hθ₁ : θ ≤ 1) (Z : ℝ → E) :
    0 ≤ ∑ x ∈ s, m x * ⟪Z x, interiorAverage s m (kernelEnvelope k) θ T Z x⟫_ℝ := by
  let F (x : ℝ) (u : Bias) := ∫ t in lengthRange T,
    interiorIntegrand s m (kernelEnvelope k) θ Z x u t
  let G (x : ℝ) (u : Bias) := ⟪m x • Z x, F x u⟫_ℝ
  have hb := kernel_bddAbove hk.continuous hc
  have hi := (integrable_kernelEnvelope_and_error hk hc hp).1
  have hf (x : ℝ) (hx : x ∈ s) : Integrable (F x) biasMeasure :=
    (integrable_interiorIntegrand_of_integrable hm hx hθ T
      (measurable_kernelEnvelope hp hb) hi Z).1.integral_prod_left
  have hg (x : ℝ) (hx : x ∈ s) : Integrable (G x) biasMeasure :=
    (hf x hx).const_inner _
  have h : 0 ≤ ∫ u, θ * ∑ x ∈ s, G x u ∂biasMeasure :=
    integral_nonneg fun u => fixed_bias_nonneg hm hθ T hp hb hi hθ₁ Z u
  rw [integral_const_mul, integral_finsetSum s hg, mul_sum] at h
  refine h.trans_eq (sum_congr rfl fun x hx => ?_)
  dsimp only [G]
  rw [integral_inner (hf x hx), real_inner_smul_left]
  change θ * (m x * ⟪Z x, ∫ u, F x u ∂biasMeasure⟫_ℝ) =
    m x * ⟪Z x, θ • ∫ u, F x u ∂biasMeasure⟫_ℝ
  rw [real_inner_smul_right, mul_left_comm]

private theorem weighted_pair_le {V W : ℝ → E} {D : ℝ} (hd : 0 ≤ D)
    (hm : ∀ y ∈ s, 0 < m y)
    (hw : (∑ x ∈ s, m x * ‖W x‖ ^ 2) ≤ (4 * D) ^ 2 * ∑ x ∈ s, m x * ‖V x‖ ^ 2) :
    (∑ x ∈ s, m x * ⟪V x, W x⟫_ℝ) ≤ 4 * D * ∑ x ∈ s, m x * ‖V x‖ ^ 2 := by
  let f (x : ℝ) := √(m x) * ‖V x‖
  let g (x : ℝ) := √(m x) * ‖W x‖
  have he (H : ℝ → E) :
      (∑ x ∈ s, (√(m x) * ‖H x‖) ^ 2) = ∑ x ∈ s, m x * ‖H x‖ ^ 2 := by
    refine sum_congr rfl fun x hx => ?_
    rw [mul_pow, sq_sqrt (hm x hx).le]
  have hle : (∑ x ∈ s, m x * ⟪V x, W x⟫_ℝ) ≤ ∑ x ∈ s, f x * g x := by
    refine sum_le_sum fun x hx => ?_
    refine (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hm x hx).le).trans_eq ?_
    dsimp only [f, g]
    rw [mul_mul_mul_comm, ← sq, sq_sqrt (hm x hx).le]
  have hcs := sum_mul_sq_le_sq_mul_sq s f g
  dsimp only [f, g] at hcs
  rw [he, he] at hcs
  have hV : 0 ≤ ∑ x ∈ s, m x * ‖V x‖ ^ 2 :=
    sum_nonneg fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _)
  refine hle.trans (le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (by norm_num) hd) hV))
  refine hcs.trans ((mul_le_mul_of_nonneg_left hw hV).trans_eq ?_)
  ring

include hm hθ in
/-- The lower bound in `l:positiveline` before applying the variation
hypothesis. The factor four comes from the ordered maximal inequality. -/
theorem quadratic_interiorAverage_lower [CompleteSpace E] (T : WithTop ℝ)
    (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k) (hp : ∀ v, 0 ≤ k v)
    (hθ₁ : θ ≤ 1) (Z : ℝ → E) :
    -(4 * ∫ v, ‖deriv k v‖) * (∑ x ∈ s, m x * ‖Z x‖ ^ 2) ≤
      ∑ x ∈ s, m x * ⟪Z x, interiorAverage s m k θ T Z x⟫_ℝ := by
  have he := sum_sq_envelope_error_le hm hθ T hk hc hp Z
  let W (x : ℝ) := interiorAverage s m (kernelEnvelope k) θ T Z x - interiorAverage s m k θ T Z x
  have h := weighted_pair_le (V := Z) (W := W)
    (D := ∫ v, ‖deriv k v‖) (integral_nonneg (fun _ => norm_nonneg _)) hm
    (by rw [mul_pow]; norm_num; exact he)
  simp only [W, inner_sub_right, mul_sub, sum_sub_distrib] at h
  rw [neg_mul]
  linarith only [h, quadratic_kernelEnvelope_nonneg hm hθ T hk hc hp hθ₁ Z]

include hm hθ in
/-- The estimate at `l:positiveline` (the appendix) in terms of the
assumed variation bound for a smooth density. -/
theorem quadratic_interiorAverage_lower_of_variation [CompleteSpace E] (T : WithTop ℝ)
    (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k) (hp : ∀ v, 0 ≤ k v)
    {C₀ J : ℝ} (hder : (∫ v, ‖deriv k v‖) ≤ C₀ / J) (hθ₁ : θ ≤ 1) (Z : ℝ → E) :
    -(4 * (C₀ / J)) * (∑ x ∈ s, m x * ‖Z x‖ ^ 2) ≤
      ∑ x ∈ s, m x * ⟪Z x, interiorAverage s m k θ T Z x⟫_ℝ := by
  refine le_trans ?_ (quadratic_interiorAverage_lower hm hθ T hk hc hp hθ₁ Z)
  exact mul_le_mul_of_nonneg_right
    (neg_le_neg (mul_le_mul_of_nonneg_left hder (by norm_num)))
    (sum_nonneg fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _))

include hm hθ in
/-- The version of `l:op` in the original measure, the appendix. We need
only the derivative part of the density bound, and the conclusion holds
for arbitrary nonnegative `c`. -/
theorem sum_sq_sub_smul_interiorAverage_le [CompleteSpace E] {T : WithTop ℝ}
    (hT : 0 < T) (hk : ContDiff ℝ 1 k) {L J C₀ : ℝ}
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ v, 0 ≤ k v)
    (hone : ∫ v, k v = 1) (hder : (∫ v, ‖deriv k v‖) ≤ C₀ / J)
    (hθ₁ : θ ≤ 1) (Z : ℝ → E) {c : ℝ} (hc : 0 ≤ c) :
    (∑ x ∈ s, m x * ‖Z x - c • interiorAverage s m k θ T Z x‖ ^ 2) ≤
      (1 + 4 * (C₀ / J) * c + 8 * c ^ 2) ^ 2 * ∑ x ∈ s, m x * ‖Z x‖ ^ 2 := by
  let W := interiorAverage s m k θ T Z
  let A := ∑ x ∈ s, m x * ‖Z x‖ ^ 2
  let B := ∑ x ∈ s, m x * ⟪Z x, W x⟫_ℝ
  let D := ∑ x ∈ s, m x * ‖W x‖ ^ 2
  have ha : 0 ≤ A := sum_nonneg fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _)
  have hb : -(4 * (C₀ / J)) * A ≤ B :=
    quadratic_interiorAverage_lower_of_variation hm hθ T hk
      (.of_support_subset_isCompact isCompact_Icc hs) hp hder hθ₁ Z
  have hd : D ≤ 16 * A := sum_sq_interiorAverage_le hm hθ hT hk.continuous hs hp hone Z
  have he : (∑ x ∈ s, m x * ‖Z x - c • W x‖ ^ 2) = A - 2 * c * B + c ^ 2 * D := by
    dsimp only [A, B, D]
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc]
    ring
  rw [he]
  refine le_trans (add_le_add
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hb (mul_nonneg zero_le_two hc)) A)
    (mul_le_mul_of_nonneg_left hd (sq_nonneg c))) ?_
  have hsq := mul_nonneg (sq_nonneg (4 * (C₀ / J) * c + 8 * c ^ 2)) ha
  change _ ≤ _ * A
  linarith only [hsq]

end RemovableSingularityLean.OrderedLine
