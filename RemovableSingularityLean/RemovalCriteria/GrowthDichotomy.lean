/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthRate
public import RemovableSingularityLean.RemovalCriteria.GrowthIteration
public import RemovableSingularityLean.RemovalCriteria.GrowthGain
import Mathlib.Tactic.Positivity

/-!
# The gap in the growth exponent

§3. The inner annulus coefficient C must work for all
small exponents. The fixed outer cost does not affect the gain.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Real
open scoped Topology

theorem growth_dichotomy {a : ℕ → ℝ} {j₀ : ℕ} {s₀ C K : ℝ} (ha : ∀ j, 0 ≤ a j)
    (hb : IsBoundedUnder (· ≤ ·) atTop (dyadicRate a)) (hs₀ : 0 < s₀) (hC : 0 < C)
    (hrec : ∀ s ∈ Set.Ioc 0 s₀, ∀ᶠ j in atTop,
      s * (∑ i ∈ Finset.Ico j₀ j, dyadicWeight a s i) ≤ K + C * dyadicWeight a s j) :
    limsup (dyadicRate a) atTop = 0 ∨ s₀ < liminf (dyadicRate a) atTop := by
  let α := limsup (dyadicRate a) atTop
  have hb' : IsBoundedUnder (· ≥ ·) atTop (dyadicRate a) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall (dyadic_rate_nonneg ha))⟩
  have hα : 0 ≤ α := le_limsup_of_le hb fun _ h => by
    obtain ⟨j,hj⟩ := h.exists
    exact (dyadic_rate_nonneg ha j).trans hj
  rcases hα.eq_or_lt with h | h
  · exact Or.inl h.symm
  right
  let m := min α s₀
  have hm : 0 < m := lt_min h hs₀
  let f := fun s : ℝ => s + log (1 + s / (2 * C)) / log 2
  have hcont : ContinuousAt f m :=
    continuousAt_id.add ((continuousAt_const.add
      (continuousAt_id.div_const (2 * C))).log
        (by change 1 + m / (2 * C) ≠ 0; positivity) |>.div_const _)
  have hlim : f m ≤ liminf (dyadicRate a) atTop := by
    refine le_of_tendsto (hcont.continuousWithinAt (s := Set.Iio m)) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hm)] with s hsm hs
    have hs' : 0 < s := hs
    obtain ⟨hsα,hss⟩ := lt_min_iff.mp (show s < min α s₀ from hsm)
    obtain ⟨c,hc,hg⟩ := growth_iteration (b := dyadicWeight a s)
      (fun i => mul_nonneg (exp_pos _).le (ha i)) hs' hC (hrec s ⟨hs',hss.le⟩)
      (dyadic_weight_unbounded ha hs' hsα j₀)
    exact growth_gain hs' hC hc hb hg
  have hlt : m < f m := lt_add_of_pos_right _ (div_pos
    (log_pos (lt_add_of_pos_right _ (by positivity))) (log_pos one_lt_two))
  exact (min_lt_iff.mp (hlt.trans_le hlim)).resolve_left
    (not_lt.mpr (liminf_le_limsup hb hb'))

end RemovableSingularityLean.RemovalCriteria
