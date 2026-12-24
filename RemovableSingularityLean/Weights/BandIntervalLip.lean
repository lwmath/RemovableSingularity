/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandIntervalSplit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Lipschitz bound for the moving bias integral

§6. The change on the fixed interval is controlled
by its length, and the two endpoint changes by the uniform bound
on the integrand. The endpoints need not be ordered.
-/

public section

namespace RemovableSingularityLean.Weights

open Set MeasureTheory
open scoped NNReal Interval

local notation "I₀" => Icc (1/4 : ℝ) (3/4)

theorem band_interval_lip {V : Set E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ}
    {K A B : ℝ≥0} (hc : ∀ z ∈ V, ContinuousOn (f z) I₀)
    (hb : ∀ z ∈ V, ∀ v ∈ I₀, ‖f z v‖ ≤ (K : ℝ))
    (hl : ∀ v ∈ I₀, LipschitzOnWith K (fun z => f z v) V)
    (ha : LipschitzOnWith A a V) (hd : LipschitzOnWith B b V)
    (hm : ∀ z ∈ V, a z ∈ I₀ ∧ b z ∈ I₀) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun z => ∫ v in a z..b z, f z v) V := by
  refine ⟨K + K * B + K * A, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  obtain ⟨hax,hbx⟩ := hm x hx
  obtain ⟨hay,hby⟩ := hm y hy
  have hsub := uIcc_subset_Icc hay hby
  have hlen : |b y - a y| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith only [hay.2,hby.1], by linarith only [hay.1,hby.2]⟩
  have hfixed : ‖∫ v in a y..b y, f x v - f y v‖ ≤ K * dist x y := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K * dist x y) ?_).trans (mul_le_of_le_one_right
        (mul_nonneg K.coe_nonneg dist_nonneg) hlen)
    intro v hv
    rw [← dist_eq_norm]
    exact (hl v (hsub (uIoc_subset_uIcc hv))).dist_le_mul x hx y hy
  have hend {r t : ℝ} (hr : r ∈ I₀) (ht : t ∈ I₀) {C : ℝ≥0}
      (h : dist r t ≤ C * dist x y) :
      ‖∫ v in t..r, f x v‖ ≤ (K : ℝ) * C * dist x y := by
    rw [Real.dist_eq] at h
    rw [mul_assoc]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun v hv =>
      hb x hx v (uIcc_subset_Icc ht hr (uIoc_subset_uIcc hv))).trans
        (mul_le_mul_of_nonneg_left h K.coe_nonneg)
  rw [dist_eq_norm, band_interval_split (hc x hx) hay hby hax hbx,
    sub_right_comm, add_sub_right_comm, ← intervalIntegral.integral_sub
      ((hc x hx).mono hsub).intervalIntegrable ((hc y hy).mono hsub).intervalIntegrable,
    NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, add_mul, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hfixed (hend hbx hby (hd.dist_le_mul x hx y hy))))
    (hend hax hay (ha.dist_le_mul x hx y hy)))

end RemovableSingularityLean.Weights
