/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted dyadic areas on either side of the growth rate

§3. The logarithm has argument 1 + a j.
The lower bound loses at most one after weighting.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Real
open scoped Topology

@[expose] noncomputable def dyadicRate (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  log (1 + a j) / ((j : ℝ) * log 2)

@[expose] noncomputable def dyadicWeight (a : ℕ → ℝ) (s : ℝ) (j : ℕ) : ℝ :=
  exp (-s * ((j : ℝ) * log 2)) * a j

theorem dyadic_rate_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (j : ℕ) :
    0 ≤ dyadicRate a j :=
  div_nonneg (log_nonneg (le_add_of_nonneg_right (ha j)))
    (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))

private theorem dyadic_time : Tendsto (fun j : ℕ => (j : ℝ) * log 2) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos (by norm_num))

theorem dyadic_weight_unbounded {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {s : ℝ} (hs : 0 < s) (hα : s < limsup (dyadicRate a) atTop)
    (j₀ : ℕ) (B : ℝ) : ∃ i : ℕ, j₀ ≤ i ∧ B < dyadicWeight a s i := by
  obtain ⟨t,hst,ht⟩ := exists_between hα
  have hb : IsBoundedUnder (· ≥ ·) atTop (dyadicRate a) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall (dyadic_rate_nonneg ha))⟩
  have hlarge := (tendsto_exp_atTop.comp
    (dyadic_time.const_mul_atTop (sub_pos.mpr hst))).eventually (eventually_gt_atTop (B + 1))
  obtain ⟨i,hi,hi₀,hj,hB⟩ := ((frequently_lt_of_lt_limsup hb.isCoboundedUnder_le ht).and_eventually
    ((eventually_ge_atTop j₀).and ((eventually_gt_atTop 0).and hlarge))).exists
  let u := (i : ℝ) * log 2
  have hu : 0 < u := mul_pos (by exact_mod_cast hj) (log_pos (by norm_num))
  have hi' := exp_lt_exp.mpr ((lt_div_iff₀ hu).mp hi)
  rw [exp_log (by linarith only [ha i] : 0 < 1 + a i)] at hi'
  have he : exp (-s * u) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hs.le) hu.le)
  refine ⟨i,hi₀,?_⟩
  change B + 1 < exp ((t - s) * u) at hB
  rw [show (t - s) * u = -s * u + t * u by ring,exp_add] at hB
  change B < exp (-s * u) * a i
  linarith only [hB,he,mul_lt_mul_of_pos_left hi' (exp_pos (-s * u))]

theorem dyadic_weight_tendsto_zero {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hb : IsBoundedUnder (· ≤ ·) atTop (dyadicRate a))
    {s : ℝ} (hα : limsup (dyadicRate a) atTop < s) :
    Tendsto (dyadicWeight a s) atTop (𝓝 0) := by
  obtain ⟨t,ht,hts⟩ := exists_between hα
  refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (exp_pos _).le (ha j)) ?_
    (tendsto_exp_neg_atTop_nhds_zero.comp (dyadic_time.const_mul_atTop (sub_pos.mpr hts)))
  filter_upwards [eventually_lt_of_limsup_lt ht hb,eventually_gt_atTop 0] with j hj hj₀
  let u := (j : ℝ) * log 2
  have hu : 0 < u := mul_pos (by exact_mod_cast hj₀) (log_pos (by norm_num))
  have h := exp_lt_exp.mpr ((div_lt_iff₀ hu).mp hj)
  rw [exp_log (by linarith only [ha j] : 0 < 1 + a j)] at h
  change exp (-s * u) * a j ≤ exp (-((s - t) * u))
  rw [show -((s - t) * u) = -s * u + t * u by ring,exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) (exp_pos _).le

end RemovableSingularityLean.RemovalCriteria
