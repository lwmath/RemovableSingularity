/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthPower
public import RemovableSingularityLean.RemovalCriteria.GrowthDichotomy
public import RemovableSingularityLean.RemovalCriteria.GrowthExhaustion
public import RemovableSingularityLean.RemovalCriteria.GrowthFatou
import Mathlib.Tactic.Linarith

/-!
# Consequences of the dyadic cutoff estimate

§3. Both parts of the estimate are used
with the same constants. At zero upper rate, exhaust the ball for
each exponent before taking the limit in the exponent.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Real
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal

local notation "μ" => surfaceMeasure E3

local notation "E" => ENNReal.ofReal

theorem growth_cutoff_limit {S : Set E3} {σ K₀ s₀ K C : ℝ} {j₀ : ℕ}
    (hs : embedded_surface S) (hp : proper_in S (ball (0 : E3) 1 \ {0}))
    (hσ : 1 < σ) (hσ₂ : σ < 2)
    (harea : ∀ᶠ r in 𝓝[>] (0 : ℝ), ((surfaceMeasure E3).restrict S) (ball 0 r \ {0}) < ⊤ ∧
      ((surfaceMeasure E3).restrict S).real (ball 0 r \ {0}) ≤ K₀ * r ^ σ)
    (hs₀ : 0 < s₀) (hK : 0 ≤ K) (hC : 0 < C)
    (hcut : ∀ s ∈ Ioc 0 s₀, ∀ᶠ j in atTop,
      let b := dyadicWeight (growthArea S) s
      E (s * ∑ i ∈ Finset.Ico j₀ j, b i) +
        (∫⁻ x in (S ∩ ball (0 : E3) (growthRadius j₀)) ∩ {x | growthRadius j < ‖x‖},
          E (‖x‖ ^ s * gapBaseCurvature S x ^ 2) ∂μ) ≤ E (K + C * b j)) :
    let a := growthArea S
    limsup (dyadicRate a) atTop < 1 ∧
    ((limsup (dyadicRate a) atTop = 0 ∧
      IntegrableOn (fun x => gapBaseCurvature S x ^ 2) (S ∩ ball (0 : E3) (growthRadius j₀)) μ) ∨
      s₀ < liminf (dyadicRate a) atTop) := by
  intro a
  obtain ⟨hb,hα⟩ := growth_power hσ₂ harea
  refine ⟨hα.trans_lt (by linarith only [hσ]),?_⟩
  have ha : ∀ j, 0 ≤ a j := growth_area_nonneg S
  have hrec (s : ℝ) (h : s ∈ Ioc 0 s₀) : ∀ᶠ j in atTop,
      s * (∑ i ∈ Finset.Ico j₀ j, dyadicWeight a s i) ≤ K + C * dyadicWeight a s j := by
    filter_upwards [hcut s h] with j hj
    have hn : 0 ≤ dyadicWeight a s j := mul_nonneg (exp_pos _).le (ha j)
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hK (mul_nonneg hC.le hn))).mp
      (le_trans le_self_add hj)
  rcases growth_dichotomy ha hb hs₀ hC hrec with hz | h
  · refine Or.inl ⟨hz,growth_fatou (K := K) hs hp hs₀ ?_⟩
    intro s h
    have ht := dyadic_weight_tendsto_zero ha hb (hz.trans_lt h.1)
    refine growth_exhaustion (C := C) (fun h₀ => (hp.1 h₀).2 rfl) ht ?_
    filter_upwards [hcut s h] with j hj
    exact le_trans le_add_self hj
  exact Or.inr h

end RemovableSingularityLean.RemovalCriteria
