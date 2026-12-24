/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightOperator
public import RemovableSingularityLean.OrderedLine.PerturbScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Line estimates for the comparison with parallel intervals

§6 and the appendix. Choose the bandwidth before the
coupling, uniformly in the center, cap and atoms. The mixed estimate
is used on two bounded inputs, with their original scales restored
after passing from the weighted square norm to the absolute integral.
-/

public section

open Finset MeasureTheory Real Filter Topology
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Finset ℝ} {m k : ℝ → ℝ} {θ L J : ℝ} {T : WithTop ℝ}

/-- Simultaneous scaling of both inputs, including the partially admitted mean. -/
theorem edgeAverage_smul (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (a b x : ℝ) :
    edgeAverage s m k θ T (fun u x y => a • Y u x y) (fun z => b • Z z) x =
      (a * b) * edgeAverage s m k θ T Y Z x := by
  have he (y : ℝ) (u : Bias) (q : ℝ) :
      entryMean s m (fun z => b • Z z) x y u q = b • entryMean s m Z x y u q := by
    unfold entryMean
    rw [smul_comm b]
    simp only [smul_add b, smul_sum, smul_comm b]
  unfold edgeAverage
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [he, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem abs_sum_le_of_square_bound {w F : ℝ → ℝ} {D : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x)
    (h : √(∑ x ∈ s, w x * F x ^ 2) ≤ D * √(∑ x ∈ s, w x)) :
    ∑ x ∈ s, w x * |F x| ≤ D * ∑ x ∈ s, w x := by
  have hh := sum_mul_le_sqrt_mul_sqrt s (fun x => √(w x) * |F x|) (fun x => √(w x))
  have he : ∑ x ∈ s, √(w x) * |F x| * √(w x) = ∑ x ∈ s, w x * |F x| :=
    sum_congr rfl fun x hx => by rw [mul_right_comm, ← sq, sq_sqrt (hw x hx)]
  have he' : ∑ x ∈ s, (√(w x) * |F x|) ^ 2 = ∑ x ∈ s, w x * F x ^ 2 :=
    sum_congr rfl fun x hx => by rw [mul_pow, sq_sqrt (hw x hx), sq_abs]
  rw [he, he', sum_congr rfl (fun x hx => sq_sqrt (hw x hx))] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right h (sqrt_nonneg _)).trans_eq ?_)
  rw [mul_assoc, ← sq, sq_sqrt (sum_nonneg hw)]

/-- Weighted absolute integral on one whole line. The scale of each
input is arbitrary and can depend on the cube. -/
theorem sum_abs_edgeAverage_weighted [CompleteSpace E] {θmin c C₀ C₁ a b : ℝ}
    (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty)
    (hmin : 0 < θmin) (hlo : θmin ≤ θ) (hθ' : θ ≤ 1) (hT : 0 < T)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1)
    (hK : ∀ v, k v ≤ C₀ / J) (hder : (∫ t, ‖deriv k t‖) ≤ C₀ / J)
    (hJ : 1 ≤ J) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)
    (hC : 0 ≤ C₁) (ha : 0 < a) (hb : 0 < b)
    (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E)
    (hYm : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → StronglyMeasurable (fun u => Y u x y))
    (hY : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ a)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, (x < y ∧ x < z) ∨ (y < x ∧ z < x) → ∀ u,
      ‖Y u x y - Y u x z‖ ≤ a * C₁ * |log (|y - x| / |z - x|)|)
    (hZ : ∀ z ∈ s, ‖Z z‖ ≤ b) :
    let W := atomWeight hm (hmin.trans_le hlo) hT hk.continuous hs c
    ∑ x ∈ s, m x * W x * |edgeAverage s m k θ T Y Z x| ≤
      a * b * (edgeNormConstant C₀ C₁ θmin * J ^ (-(1 / 3 : ℝ)) +
        edgeWeightConstant J θmin * c) * ∑ x ∈ s, m x * W x := by
  intro W
  let U := fun u x y => a⁻¹ • Y u x y
  let V := fun z => b⁻¹ • Z z
  have hu (x) (hx : x ∈ s) (y) (hy : y ∈ s) (h : y ≠ x) (u : Bias) : ‖U u x y‖ ≤ 1 := by
    unfold U
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_le_iff₀ ha, mul_one]
    exact hY x hx y hy h u
  have hv (z) (hz : z ∈ s) : ‖V z‖ ≤ 1 := by
    unfold V
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), inv_mul_le_iff₀ hb, mul_one]
    exact hZ z hz
  have hl (x) (hx : x ∈ s) (y) (hy : y ∈ s) (z) (hz : z ∈ s)
      (h : (x < y ∧ x < z) ∨ (y < x ∧ z < x)) (u : Bias) :
      ‖U u x y - U u x z‖ ≤ C₁ * |log (|y - x| / |z - x|)| := by
    unfold U
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      inv_mul_le_iff₀ ha, ← mul_assoc]
    exact hLip x hx y hy z hz h u
  have he := norm_edgeAverage_weighted hm hne (hmin.trans_le hlo) hθ' hT hs hp hone hc hc'
    hmin hlo U hu (fun x hx y hy h => (hYm x hx y hy h).fun_const_smul a⁻¹) hk hK hder hJ hC hl hv
  have hw (x) (hx : x ∈ s) : 0 ≤ m x * W x := mul_nonneg (hm x hx).le (exp_pos _).le
  have h := abs_sum_le_of_square_bound hw he
  rw [mul_assoc (a * b)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (mul_pos ha hb).le)
  rw [mul_sum]
  refine sum_le_sum fun x _ => le_of_eq ?_
  have eq := edgeAverage_smul (s := s) (m := m) (k := k) (θ := θ) (T := T) U V a b x
  simp only [U, V, smul_inv_smul₀ ha.ne', smul_inv_smul₀ hb.ne'] at eq
  rw [eq, abs_mul, abs_of_pos (mul_pos ha hb), mul_left_comm]

private theorem line_coefficients_small {ε : ℝ} (hε : 0 < ε) (C₀ C₁ θmin : ℝ) :
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 6 ∧
      ∀ c : ℝ, 0 < c → c ≤ c₀ →
        1 + 4 * (C₀ / J) * c + (8 + √(interiorColumnConstant C₀ J θmin)) * c ^ 2 ≤ 1 + ε * c ∧
        edgeNormConstant C₀ C₁ θmin * J ^ (-(1 / 3 : ℝ)) + edgeWeightConstant J θmin * c ≤ ε := by
  have ha : Tendsto (fun J : ℝ => 4 * (C₀ / J)) atTop (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_const_nhds (x := C₀) |>.div_atTop (tendsto_id (α := ℝ) (x := atTop))).const_mul (4 : ℝ)
  have hb : Tendsto (fun J : ℝ => edgeNormConstant C₀ C₁ θmin * J ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul
      (edgeNormConstant C₀ C₁ θmin)
  obtain ⟨j, hj⟩ := eventually_atTop.mp
    ((ha.eventually (gt_mem_nhds (half_pos hε))).and (hb.eventually (gt_mem_nhds (half_pos hε))))
  refine ⟨max 1 j, le_max_left _ _, ?_⟩
  intro J hJ
  obtain ⟨hl, hr⟩ := hj J ((le_max_right _ _).trans hJ)
  let A := 8 + √(interiorColumnConstant C₀ J θmin)
  let B := edgeWeightConstant J θmin
  have hs (r : ℝ) : ∀ᶠ c : ℝ in 𝓝 0, r * c < ε / 2 :=
    ((show Continuous (fun x : ℝ => r * x) from continuous_const.mul continuous_id').continuousAt
      (x := (0 : ℝ))).eventually
      (gt_mem_nhds (show r * 0 < ε / 2 by rw [mul_zero]; exact half_pos hε))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp ((hs A).and (hs B))
  refine ⟨min (δ / 2) (1 / 6), lt_min (half_pos hδ) (by norm_num), min_le_right _ _, ?_⟩
  intro c hc hc'
  obtain ⟨h₁, h₂⟩ := h (y := c) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc]
    exact (hc'.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  constructor
  · have hsum : 4 * (C₀ / J) + A * c ≤ ε := by linarith only [hl, h₁]
    unfold A at hsum
    linarith only [mul_le_mul_of_nonneg_right hsum hc.le]
  · unfold B at h₂
    linarith only [hr, h₂]

/-- Simultaneous bounds on every line of every cube. The bandwidth threshold
depends only on the fixed kernel, lower exponent, logarithmic Lipschitz bound
and target error. The coupling threshold can also depend on the bandwidth.
In particular, no estimate on the total number of labels enters either one. -/
theorem exists_line_scales {ε C₁ θmin : ℝ} (hε : 0 < ε) (hC : 0 ≤ C₁) (hmin : 0 < θmin)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Set.Icc (-1) 1)
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1) :
    ∃ J₀ : ℝ, ∃ hJ₀ : 1 ≤ J₀, ∀ J : ℝ, ∀ hJ : J₀ ≤ J, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 6 ∧
      ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
        {s : Finset ℝ} {m : ℝ → ℝ} {θ : ℝ} {T : WithTop ℝ},
      ∀ (hm : ∀ z ∈ s, 0 < m z), s.Nonempty → ∀ (hlo : θmin ≤ θ), θ ≤ 1 →
      ∀ (hT : 0 < T) (L : ℝ),
        let g := scaledKernel k L J
        let W := atomWeight hm (hmin.trans_le hlo) hT (continuous_scaledKernel hk.continuous L J)
          (scaledKernel_support hs (zero_lt_one.trans_le (hJ₀.trans hJ)) L) c
        (∀ Z : ℝ → F,
          √(∑ x ∈ s, m x * W x * ‖Z x - c • interiorAverage s m g θ T Z x‖ ^ 2) ≤
            (1 + ε * c) * √(∑ x ∈ s, m x * W x * ‖Z x‖ ^ 2)) ∧
        ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ (Y : Bias → ℝ → ℝ → F) (Z : ℝ → F),
          (∀ x ∈ s, ∀ y ∈ s, y ≠ x → StronglyMeasurable (fun u => Y u x y)) →
          (∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ a) →
          (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, (x < y ∧ x < z) ∨ (y < x ∧ z < x) → ∀ u,
            ‖Y u x y - Y u x z‖ ≤ a * C₁ * |log (|y - x| / |z - x|)|) →
          (∀ z ∈ s, ‖Z z‖ ≤ b) →
          ∑ x ∈ s, m x * W x * |edgeAverage s m g θ T Y Z x| ≤
            a * b * ε * ∑ x ∈ s, m x * W x := by
  obtain ⟨K, _, hK⟩ := exists_scaledKernel_bound hk.continuous hs
  let C₀ := max K (∫ t, |deriv k t|)
  obtain ⟨J₀, hJ₀, h⟩ := line_coefficients_small hε C₀ C₁ θmin
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ
  obtain ⟨c₀, hc₀, hc₀', hh⟩ := h J hJ
  refine ⟨c₀, hc₀, hc₀', ?_⟩
  intro c hc hc' F _ _ _ s m θ T hm hne hlo hθ' hT L g W
  have h₁ := hJ₀.trans hJ
  have hj := zero_lt_one.trans_le h₁
  have h₂ : c ≤ 1 / 2 := by linarith only [hc', hc₀']
  have hg := contDiff_scaledKernel hk L J
  have hgs := scaledKernel_support hs hj L
  have hgp := scaledKernel_nonneg hp hj L
  have hgn := (integral_scaledKernel hj k L).trans hone
  have hgK (v) : g v ≤ C₀ / J :=
    (hK L J hj v).trans (div_le_div_of_nonneg_right (le_max_left _ _) hj.le)
  have hgd : (∫ t, ‖deriv g t‖) ≤ C₀ / J := by
    simp only [g, Real.norm_eq_abs, integral_abs_deriv_scaledKernel hj hk]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hj.le
  obtain ⟨hH, hB⟩ := hh c hc hc'
  constructor
  · intro Z
    refine (norm_sub_smul_interiorAverage_weighted hm hne (hmin.trans_le hlo) hθ' hT hgs
      hgp hgn hj.le hc.le h₂ hmin hlo hgK hg hgd Z).trans ?_
    exact mul_le_mul_of_nonneg_right hH (sqrt_nonneg _)
  · intro a b ha hb Y Z hYm hY hLip hZ
    refine (sum_abs_edgeAverage_weighted hm hne hmin hlo hθ' hT hg hgs hgp hgn hgK hgd
      h₁ hc.le h₂ hC ha hb Y Z hYm hY hLip hZ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (mul_pos ha hb).le)
      (sum_nonneg fun x hx => mul_nonneg (hm x hx).le (exp_pos _).le)

end RemovableSingularityLean.OrderedLine
