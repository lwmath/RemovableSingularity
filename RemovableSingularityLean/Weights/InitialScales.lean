/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthPower
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scales for the first weight

§6. Select the sequence once, before choosing the
exponential loss. The logarithm in the rate includes the extra one.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

@[expose] noncomputable def initialScale (j : ℕ) : ℝ := (j : ℝ) * log 2

theorem initial_scale_top : Tendsto initialScale atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos one_lt_two)

theorem initial_scales {S : Set E3} {α : ℝ}
    (hb : IsBoundedUnder (· ≤ ·) atTop (dyadicRate (growthArea S)))
    (ha : limsup (dyadicRate (growthArea S)) atTop = α) (hα : 0 < α) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
        exp (-δ * initialScale (j i)) ≤ dyadicWeight (growthArea S) α (j i) := by
  let a := growthArea S
  have hc : IsBoundedUnder (· ≥ ·) atTop (dyadicRate a) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall (dyadic_rate_nonneg (growth_area_nonneg S)))⟩
  obtain ⟨k,hk,hk'⟩ := exists_seq_tendsto_limsup hc.isCoboundedUnder_le hb
  obtain ⟨f,hf,hkf⟩ := strictMono_subseq_of_tendsto_atTop hk'
  rw [ha] at hk
  let j := k ∘ f
  have hj : Tendsto (dyadicRate a ∘ j) atTop (𝓝 α) := hk.comp hf.tendsto_atTop
  refine ⟨j,hkf,hj,?_⟩
  intro δ hδ
  let b := min (δ/2) (α/2)
  have h₁ : 0 < b := lt_min (half_pos hδ) (half_pos hα)
  have h₂ : b < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h₃ : b < α := (min_le_right _ _).trans_lt (half_lt_self hα)
  have ht := initial_scale_top.comp hkf.tendsto_atTop
  have he := tendsto_exp_atTop.comp (ht.const_mul_atTop (sub_pos.mpr h₂))
  have he' := tendsto_exp_atTop.comp (ht.const_mul_atTop (sub_pos.mpr h₃))
  filter_upwards [hj.eventually (lt_mem_nhds (sub_lt_self α h₁)),
    ht.eventually (eventually_gt_atTop 0), he.eventually (eventually_gt_atTop 2),
    he'.eventually (eventually_gt_atTop 2)] with i hi hu hv hw
  let M := initialScale (j i)
  have h := exp_lt_exp.mpr ((lt_div_iff₀ (show 0 < M from hu)).mp
    (show α - b < log (1 + a (j i)) / M from hi))
  rw [exp_log (by linarith only [growth_area_nonneg S (j i)] : 0 < 1 + a (j i))] at h
  change 2 < exp ((δ - b) * M) at hv
  have hbig := mul_lt_mul_of_pos_right hv (exp_pos (-δ * M))
  rw [← exp_add, show (δ - b) * M + -δ * M = -b * M by ring] at hbig
  have hsmall : exp (-α * M) ≤ exp (-b * M) / 2 := by
    change 2 < exp ((α - b) * M) at hw
    have H := mul_lt_mul_of_pos_right hw (exp_pos (-α * M))
    rw [← exp_add, show (α - b) * M + -α * M = -b * M by ring] at H
    linarith only [H]
  have hx := mul_lt_mul_of_pos_left h (exp_pos (-α * M))
  rw [← exp_add, show -α * M + (α - b) * M = -b * M by ring] at hx
  change exp (-δ * M) ≤ exp (-α * M) * a (j i)
  linarith only [hx,hsmall,hbig]

end RemovableSingularityLean.Weights
