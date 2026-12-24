/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightPacking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential moment of the loss of radius

For each center, maximize the logarithmic gain from a smaller radius
minus distance in units of the center radius. The closed ball at the
maximizer supplies enough mass to pay for this gain. Maximality
prevents the radii of atoms in that ball from being too small.
Summing the resulting estimate with the packing kernel proves an
exponential moment, uniformly even without a cutoff on the centers.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}
variable {θmin c : ℝ}

/-- Extension of the logarithmic average by zero off the atoms. -/
@[expose] noncomputable def atomPhi (hm : ∀ z ∈ s, 0 < m z) (hθ : 0 < θ)
    (hT : 0 < T) (hk : Continuous k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (x : ℝ) : ℝ :=
  if hx : x ∈ s then logAverage hm hx hθ hT hk hs else 0

/-- Weight as a function of the position, for use in finite sums.
Only its restriction to `s` is used. -/
@[expose] noncomputable def atomWeight (hm : ∀ z ∈ s, 0 < m z) (hθ : 0 < θ)
    (hT : 0 < T) (hk : Continuous k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (c x : ℝ) : ℝ :=
  exp (c * atomPhi hm hθ hT hk hs x)

/-- Distance-penalized maximum of the logarithmic loss of radius. -/
@[expose] noncomputable def radiusLoss (s : Finset ℝ) (hne : s.Nonempty)
    (R : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  s.sup' hne (fun y => θ * (log (R x) - log (R y)) - |x - y| / R x)

theorem le_radiusLoss (hne : s.Nonempty) (R : ℝ → ℝ) (θ x : ℝ) (hy : y ∈ s) :
    θ * (log (R x) - log (R y)) - |x - y| / R x ≤ radiusLoss s hne R θ x :=
  le_sup' (fun y => θ * (log (R x) - log (R y)) - |x - y| / R x) hy

theorem radiusLoss_nonneg (hne : s.Nonempty) (R : ℝ → ℝ) (θ : ℝ) (hx : x ∈ s) :
    0 ≤ radiusLoss s hne R θ x := by
  simpa only [sub_self, abs_zero, zero_div, mul_zero] using le_radiusLoss hne R θ x hx

variable (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty) (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)

theorem atomPhi_eq (hx : x ∈ s) :
    atomPhi hm hθ hT hk hs x = logAverage hm hx hθ hT hk hs := by
  simp only [atomPhi, hx, ↓reduceDIte]

theorem atomWeight_eq (hx : x ∈ s) (c : ℝ) :
    atomWeight hm hθ hT hk hs c x = crossingWeight hm hx hθ hT hk hs c := by
  rw [atomWeight, atomPhi_eq hm hθ hT hk hs hx, crossingWeight]

theorem atomWeight_pos (c x : ℝ) : 0 < atomWeight hm hθ hT hk hs c x := exp_pos _

include hθ hT in
theorem log_capLength_sub_le (hx : 0 < x) (hy : 0 < y)
    {b : ℝ} (hb : 0 ≤ b) (hxy : θ * (log x - log y) ≤ b) :
    θ * (log (capLength T x) - log (capLength T y)) ≤ b := by
  rcases le_total x y with h | h
  · have hl : capLength T x ≤ capLength T y := le_capLength_iff.mpr
      ⟨(capLength_le T x).trans h, (le_capLength_iff.mp (le_refl (capLength T x))).2⟩
    exact (mul_nonpos_of_nonneg_of_nonpos hθ.le
      (sub_nonpos.mpr (log_le_log (capLength_pos hT hx) hl))).trans hb
  · have hl := log_capLength_contraction hT hx hy
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hy h))] at hl
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl) hθ.le).trans hxy

include hθ' hp hone in
theorem atomPhi_sub_le (hx : x ∈ s) (hy : y ∈ s) {b : ℝ} (hb : 0 ≤ b)
    (hxy : θ * (log (symmetricRadius s m θ L x) - log (symmetricRadius s m θ L y)) ≤ b) :
    atomPhi hm hθ hT hk hs x - atomPhi hm hθ hT hk hs y ≤ 2 * (J + log 4) + b := by
  rw [atomPhi_eq hm hθ hT hk hs hx, atomPhi_eq hm hθ hT hk hs hy]
  have hx' := (abs_le.mp (logAverage_radius_le hm hx hθ hT hk hs hp hone hθ')).2
  have hy' := (abs_le.mp (logAverage_radius_le hm hy hθ hT hk hs hp hone hθ')).1
  have hl := log_capLength_sub_le hθ hT (symmetricRadius_pos hm ⟨_, hx⟩ hθ L x)
    (symmetricRadius_pos hm ⟨_, hx⟩ hθ L y) hb hxy
  linarith only [hx', hy', hl]

variable (hJ : 0 ≤ J) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)

private theorem loss_exponent_le {a d e p b v C : ℝ} (hC : 0 ≤ C)
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) (ha : 0 ≤ a) (hp : p = a - d)
    (he : e ≤ d + 1) (hb : b - e ≤ p) (hv : v ≤ 2 * C + (a + 1)) :
    c * v + p / 4 ≤ C + 1 + (a - e / 4 - b / 4) := by
  have hh := (mul_le_mul_of_nonneg_left hv hc).trans
    (mul_le_mul_of_nonneg_right hc' (by positivity))
  linarith only [hh, hp, he, hb]

include hne hθ' hp hone hJ hc hc' in
private theorem loss_charge_atom (hx : x ∈ s)
    (hmax : radiusLoss s hne (symmetricRadius s m θ L) θ x =
      θ * (log (symmetricRadius s m θ L x) - log (symmetricRadius s m θ L y)) -
        |x - y| / symmetricRadius s m θ L x)
    {z : ℝ} (hz : z ∈ s) (hd : |y - z| ≤ symmetricRadius s m θ L y) :
    let R := symmetricRadius s m θ L
    let W := atomWeight hm hθ hT hk hs c
    R z ≤ 2 * R x ∧
      W x * exp (radiusLoss s hne R θ x / 4) * exp (L + θ * log (R y)) ≤
        exp (J + log 4 + 1) * (W z * packingKernel R θ L z x) := by
  intro R W
  have hR (a : ℝ) : 0 < R a := symmetricRadius_pos hm hne hθ L a
  have hxy : 0 ≤ θ * (log (R x) - log (R y)) := by
    have hh := radiusLoss_nonneg hne R θ hx
    rw [hmax] at hh
    exact (div_nonneg (abs_nonneg _) (hR x).le).trans (sub_nonneg.mp hh)
  have hr : R y ≤ R x := (log_le_log_iff (hR y) (hR x)).mp
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right hxy hθ))
  have hd' : |x - z| / R x ≤ |x - y| / R x + 1 := by
    rw [← div_self (hR x).ne', ← add_div]
    exact div_le_div_of_nonneg_right
      ((abs_sub_le x y z).trans (add_le_add_right (hd.trans hr) _)) (hR x).le
  have hb := le_radiusLoss hne R θ x hz
  change radiusLoss s hne R θ x = θ * (log (R x) - log (R y)) - |x - y| / R x at hmax
  have hlog : θ * (log (R x) - log (R z)) ≤ θ * (log (R x) - log (R y)) + 1 := by
    linarith only [hb, hd', hmax]
  have hw := atomPhi_sub_le hm hθ hθ' hT hk hs hp hone hx hz
    (add_nonneg hxy zero_le_one) hlog
  have hh := loss_exponent_le (add_nonneg hJ (log_nonneg (by norm_num : (1 : ℝ) ≤ 4)))
    hc hc' hxy hmax hd' hb hw
  constructor
  · have hl : R z - R y ≤ |y - z| :=
      (abs_sub_le_iff.mp (symmetricRadius_lipschitz hm hne hθ L y z)).2
    linarith only [hl, hr, show |y - z| ≤ R y from hd]
  · unfold W atomWeight packingKernel spatialFactor
    simp only [← exp_add]
    rw [exp_le_exp]
    rw [show |x - z| / (4 * R x) = (|x - z| / R x) / 4 by rw [div_mul_eq_div_div_swap]]
    linarith only [hh]

include hne hθ' hp hone hJ hc hc' in
theorem radiusLoss_row (hx : x ∈ s) :
    let R := symmetricRadius s m θ L
    let W := atomWeight hm hθ hT hk hs c
    W x * exp (radiusLoss s hne R θ x / 4) ≤ exp (J + log 4 + 1) *
      ∑ z ∈ s with R z ≤ 2 * R x, m z * (W z * packingKernel R θ L z x) := by
  intro R W
  let P := W x * exp (radiusLoss s hne R θ x / 4)
  have hP : 0 ≤ P := mul_nonneg (exp_pos _).le (exp_pos _).le
  obtain ⟨y, hy, hmax⟩ := exists_mem_eq_sup' hne
    (fun y => θ * (log (R x) - log (R y)) - |x - y| / R x)
  let A := s.filter (fun z => |y - z| ≤ R y)
  have ha (z : ℝ) (hz : z ∈ A) := loss_charge_atom hm hne hθ hθ' hT hk hs hp hone hJ hc hc'
    hx hmax (mem_filter.mp hz).1 (mem_filter.mp hz).2
  have hs' : A ⊆ s.filter (fun z => R z ≤ 2 * R x) := fun z hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1, (ha z hz).1⟩
  have hm' : 1 ≤ (∑ z ∈ A, m z) * exp (L + θ * log (R y)) := by
    have hh := (symmetricRadius_isLeast hm hne hθ L y).1
    have h : exp (-L) ≤ (∑ z ∈ A, m z) * (R y) ^ θ := hh.2
    rw [rpow_def_of_pos hh.1, mul_comm (log (R y))] at h
    rw [exp_add, mul_left_comm]
    exact le_trans (by rw [← exp_add, add_neg_cancel, exp_zero])
      (mul_le_mul_of_nonneg_left h (exp_pos L).le)
  calc
    _ ≤ P * ((∑ z ∈ A, m z) * exp (L + θ * log (R y))) := le_mul_of_one_le_right hP hm'
    _ = ∑ z ∈ A, m z * (P * exp (L + θ * log (R y))) := by
      rw [← sum_mul, mul_left_comm]
    _ ≤ ∑ z ∈ A, exp (J + log 4 + 1) * (m z * (W z * packingKernel R θ L z x)) := by
      refine sum_le_sum fun z hz => ?_
      rw [mul_left_comm (exp _)]
      exact mul_le_mul_of_nonneg_left (ha z hz).2 (hm z (mem_filter.mp hz).1).le
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs' ?_) (exp_pos _).le
      intro z hz _
      exact mul_nonneg (hm z (mem_filter.mp hz).1).le
        (mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (exp_pos _).le))

/-- The uniform constant in the exponential moment bound. -/
@[expose] noncomputable def radiusMomentConstant (J θmin : ℝ) : ℝ :=
  exp (J + log 4 + 1) * (2 * scaleConstant θmin)

include hne hθ' hp hone hJ hc hc' in
/-- Uniform exponential moment of the loss of radius for the actual
truncated crossing weights. No upper restriction on the radii occurs. -/
theorem sum_exp_radiusLoss_le (hmin : 0 < θmin) (hlo : θmin ≤ θ) :
    let R := symmetricRadius s m θ L
    let W := atomWeight hm hθ hT hk hs c
    (∑ x ∈ s, m x * W x * exp (radiusLoss s hne R θ x / 4)) ≤
      radiusMomentConstant J θmin * ∑ x ∈ s, m x * W x := by
  intro R W
  let K := packingKernel R θ L
  let C := exp (J + log 4 + 1)
  have hC : 0 ≤ C := (exp_pos _).le
  calc
    _ ≤ C * ∑ x ∈ s, ∑ z ∈ s with R z ≤ 2 * R x, m z * W z * (m x * K z x) := by
      rw [mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (radiusLoss_row hm hne hθ hθ' hT hk hs hp hone hJ hc
        hc' hx) (hm x hx).le).trans_eq ?_
      rw [mul_left_comm, mul_sum]
      exact congrArg (C * ·) (sum_congr rfl fun z _ => by unfold K W R; ring)
    _ = C * ∑ z ∈ s, m z * W z * ∑ x ∈ s with R z ≤ 2 * R x, m x * K z x := by
      simp only [sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
    _ ≤ _ := by
      rw [radiusMomentConstant, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [mul_sum]
      refine sum_le_sum fun z hz => ?_
      rw [mul_comm (2 * scaleConstant θmin)]
      exact mul_le_mul_of_nonneg_left (sum_packingKernel_le hm hne hθ hθ' hmin hlo L z)
        (mul_nonneg (hm z hz).le (exp_pos _).le)

end RemovableSingularityLean.OrderedLine
