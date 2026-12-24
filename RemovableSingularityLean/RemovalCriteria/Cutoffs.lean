/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import RemovableSingularityLean.RemovalCriteria.Wulff
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Smooth cutoffs for the Wulff test

§3. Use a single smooth transition to shrink the
inner radius and separately sharpen the outer cutoff. The outer cutoff with
index zero stays fixed when estimating the mass at the endpoint.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Set Topology Real

/-- The transition width tends to zero and never exceeds 1/2. -/
@[expose] noncomputable def wulffWidth (k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹

/-- Inner cutoff η, rising from zero at ε to one at 2ε. -/
@[expose] noncomputable def wulffInnerCutoff (k : ℕ) (r : ℝ) : ℝ :=
  smoothTransition (((k : ℝ) + 2) * r - 1)

/-- Outer cutoff χ, falling from one at 1 − ε to zero at 1. -/
@[expose] noncomputable def wulffOuterCutoff (j : ℕ) (s : ℝ) : ℝ :=
  smoothTransition (((j : ℝ) + 2) * (1 - s))

theorem wulffWidth_pos (k : ℕ) : 0 < wulffWidth k := by
  unfold wulffWidth
  positivity

theorem wulffWidth_le_half (k : ℕ) : wulffWidth k ≤ 1 / 2 := by
  rw [wulffWidth, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg k))

theorem tendsto_wulffWidth : Tendsto wulffWidth atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)

theorem contDiff_wulffInnerCutoff (k : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (wulffInnerCutoff k) :=
  (smoothTransition.contDiff (n := n)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_wulffOuterCutoff (j : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (wulffOuterCutoff j) :=
  (smoothTransition.contDiff (n := n)).comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id))

theorem monotone_wulffInnerCutoff (k : ℕ) : Monotone (wulffInnerCutoff k) := by
  intro r s h
  exact smoothTransition.monotone
    (sub_le_sub (mul_le_mul_of_nonneg_left h (by positivity)) le_rfl)

theorem antitone_wulffOuterCutoff (j : ℕ) : Antitone (wulffOuterCutoff j) := by
  intro r s h
  exact smoothTransition.monotone
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (by positivity))

theorem wulffInnerCutoff_mem (k : ℕ) (r : ℝ) : wulffInnerCutoff k r ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem wulffOuterCutoff_mem (j : ℕ) (s : ℝ) : wulffOuterCutoff j s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem wulffInnerCutoff_zero (k : ℕ) (r : ℝ) (hr : r ≤ wulffWidth k) :
    wulffInnerCutoff k r = 0 := by
  apply smoothTransition.zero_of_nonpos
  apply sub_nonpos.mpr
  exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (k : ℝ) + 2)).trans_eq
    (mul_inv_cancel₀ (by positivity))

theorem wulffInnerCutoff_one (k : ℕ) (r : ℝ) (hr : 2 * wulffWidth k ≤ r) :
    wulffInnerCutoff k r = 1 := by
  apply smoothTransition.one_of_one_le
  have h := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (k : ℝ) + 2)
  rw [wulffWidth, mul_left_comm, mul_inv_cancel₀ (by positivity)] at h
  linarith only [h]

theorem wulffOuterCutoff_zero (j : ℕ) (s : ℝ) (hs : 1 ≤ s) :
    wulffOuterCutoff j s = 0 :=
  smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (sub_nonpos.mpr hs))

theorem wulffOuterCutoff_one_of_width (j : ℕ) (s : ℝ) (hs : wulffWidth j ≤ 1 - s) :
    wulffOuterCutoff j s = 1 := by
  apply smoothTransition.one_of_one_le
  exact (mul_inv_cancel₀ (by positivity : (j : ℝ) + 2 ≠ 0)).symm.trans_le
    (mul_le_mul_of_nonneg_left hs (by positivity))

theorem wulffOuterCutoff_one (j : ℕ) (s : ℝ) (hs : s ≤ 1 / 2) :
    wulffOuterCutoff j s = 1 :=
  wulffOuterCutoff_one_of_width j s ((wulffWidth_le_half j).trans (by linarith only [hs]))

theorem eventually_wulffInnerCutoff_one (r : ℝ) (hr : 0 < r) :
    ∀ᶠ k in atTop, wulffInnerCutoff k r = 1 := by
  filter_upwards [tendsto_wulffWidth.eventually_lt_const (half_pos hr)] with k hk
  exact wulffInnerCutoff_one k r (by linarith only [hk])

theorem tendsto_wulffOuterCutoff (s : ℝ) (hs : s < 1) :
    Tendsto (fun j => wulffOuterCutoff j s) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_wulffWidth.eventually_lt_const (sub_pos.mpr hs)] with j hj
  exact (wulffOuterCutoff_one_of_width j s hj.le).symm

/-- The derivative bound is the maximum of the transition slope on [0,1]
times the inverse transition width. At outer index zero the multiplier is two. -/
@[expose] noncomputable def wulffCutoffSlope (j : ℕ) : ℝ :=
  (⨆ u : Icc (0 : ℝ) 1, ‖deriv smoothTransition u.val‖) * ((j : ℝ) + 2)

private theorem transition_slope_le (s : ℝ) :
    ‖deriv smoothTransition s‖ ≤ ⨆ u : Icc (0 : ℝ) 1, ‖deriv smoothTransition u.val‖ := by
  have hc := (smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hc.norm.continuousOn
  rw [hm.iSup_eq hx]
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact hm hs
  have hzero : deriv smoothTransition s = 0 := by
    rcases lt_or_ge s 0 with h | h
    · have he : smoothTransition =ᶠ[𝓝 s] (fun _ => 0) :=
        (eventually_lt_nhds h).mono fun _ hu => smoothTransition.zero_of_nonpos hu.le
      rw [he.deriv_eq, deriv_const]
    · have h' : 1 < s := lt_of_not_ge fun h' => hs ⟨h, h'⟩
      have he : smoothTransition =ᶠ[𝓝 s] (fun _ => 1) :=
        (eventually_gt_nhds h').mono fun _ hu => smoothTransition.one_of_one_le hu.le
      rw [he.deriv_eq, deriv_const]
  rw [hzero, norm_zero]
  exact norm_nonneg _

private theorem transition_hasDerivAt (u : ℝ) :
    HasDerivAt smoothTransition (deriv smoothTransition u) u :=
  ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero u).hasDerivAt

/-- The inner derivative has the favorable sign in §3. -/
theorem deriv_wulffInnerCutoff_bounds (k : ℕ) (r : ℝ) :
    0 ≤ deriv (wulffInnerCutoff k) r ∧
    ‖deriv (wulffInnerCutoff k) r‖ ≤ wulffCutoffSlope k := by
  refine ⟨(monotone_wulffInnerCutoff k).deriv_nonneg, ?_⟩
  have ha := ((hasDerivAt_id' r).const_mul ((k : ℝ) + 2)).sub_const 1
  have hd := (transition_hasDerivAt _).comp r ha
  have he : deriv (wulffInnerCutoff k) r =
      deriv smoothTransition (((k : ℝ) + 2) * r - 1) * (((k : ℝ) + 2) * 1) := hd.deriv
  rw [he, mul_one, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 2)]
  exact mul_le_mul_of_nonneg_right (transition_slope_le _) (by positivity)

theorem deriv_wulffOuterCutoff_bounds (j : ℕ) (s : ℝ) :
    deriv (wulffOuterCutoff j) s ≤ 0 ∧
    ‖deriv (wulffOuterCutoff j) s‖ ≤ wulffCutoffSlope j := by
  refine ⟨(antitone_wulffOuterCutoff j).deriv_nonpos, ?_⟩
  have ha := ((hasDerivAt_id' s).const_sub 1).const_mul ((j : ℝ) + 2)
  have hd := (transition_hasDerivAt _).comp s ha
  have he : deriv (wulffOuterCutoff j) s =
      deriv smoothTransition (((j : ℝ) + 2) * (1 - s)) * (((j : ℝ) + 2) * -1) := hd.deriv
  rw [he, mul_neg_one, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 2)]
  exact mul_le_mul_of_nonneg_right (transition_slope_le _) (by positivity)

/-- The single slope bound needed for the annular constant in the power estimate. -/
theorem norm_deriv_wulffOuterCutoff_zero_le (s : ℝ) :
    ‖deriv (wulffOuterCutoff 0) s‖ ≤
      (⨆ u : Icc (0 : ℝ) 1, ‖deriv smoothTransition u.val‖) * 2 := by
  simpa only [wulffCutoffSlope, Nat.cast_zero, zero_add] using
    (deriv_wulffOuterCutoff_bounds 0 s).2

/-- The cutoffs satisfy all assumptions of the limiting argument in Power
and the sign and differentiability requirements of the geometric test. -/
theorem wulffCutoffs_spec :
    (∀ k, Measurable (wulffInnerCutoff k)) ∧
    (∀ j, ContDiff ℝ 1 (wulffOuterCutoff j)) ∧
    (∀ k r, wulffInnerCutoff k r ∈ Icc (0 : ℝ) 1) ∧
    (∀ j s, wulffOuterCutoff j s ∈ Icc (0 : ℝ) 1) ∧
    (∀ k, ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ ε, wulffInnerCutoff k r = 0) ∧
    (∀ j s, 1 ≤ s → wulffOuterCutoff j s = 0) ∧
    (∀ j s, s ≤ 1 / 2 → wulffOuterCutoff j s = 1) ∧
    (∀ j s, ‖deriv (wulffOuterCutoff j) s‖ ≤ wulffCutoffSlope j) ∧
    (∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, wulffInnerCutoff k r = 1) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, Tendsto (fun j => wulffOuterCutoff j s) atTop (𝓝 1)) ∧
    (∀ k, ContDiff ℝ 1 (wulffInnerCutoff k)) ∧
    (∀ k, Monotone (wulffInnerCutoff k)) ∧
    (∀ j, Antitone (wulffOuterCutoff j)) :=
  ⟨fun k => (contDiff_wulffInnerCutoff k (n := 1)).continuous.measurable,
    fun j => contDiff_wulffOuterCutoff j (n := 1), wulffInnerCutoff_mem, wulffOuterCutoff_mem,
    fun k => ⟨wulffWidth k, wulffWidth_pos k, wulffInnerCutoff_zero k⟩,
    wulffOuterCutoff_zero, wulffOuterCutoff_one, fun j s => (deriv_wulffOuterCutoff_bounds j s).2,
    eventually_wulffInnerCutoff_one, fun s hs => tendsto_wulffOuterCutoff s hs.2,
    fun k => contDiff_wulffInnerCutoff k (n := 1), monotone_wulffInnerCutoff,
    antitone_wulffOuterCutoff⟩

/-- Choose σ and t₀ before any cutoff or measure, using the radius R of the
moving-field estimates and the extra chart margin for differentiation. -/
theorem exists_wulff_parameters {δ C R U : ℝ} (hδ : 0 < δ) (hδ₂ : δ < 2)
    (hC : 0 ≤ C) (hR : 0 < R) (hU : 0 < U) :
    ∃ σ t₀ : ℝ, 1 < σ ∧ σ < 2 ∧ 0 < t₀ ∧ 2 * t₀ < R ∧ 3 * t₀ * U < 1 ∧
      (2 - δ) * σ ≤ 2 - 2 * C * t₀ := by
  obtain ⟨σ, t₀, hσ, hσ₂, ht, ht₀, hs⟩ := exists_wulff_exponent hδ hδ₂ hC
    (lt_min (half_pos hR) (by positivity : 0 < (1 / 2 : ℝ) / U))
  refine ⟨σ, t₀, hσ, hσ₂, ht, (ht₀.trans (min_le_left _ _)).trans_lt (half_lt_self hR), ?_, hs⟩
  have hsmall := (le_div_iff₀ hU).mp (ht₀.trans (min_le_right _ _))
  linarith only [hsmall]

end RemovableSingularityLean.RemovalCriteria
