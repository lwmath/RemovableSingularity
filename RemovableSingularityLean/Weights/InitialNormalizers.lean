/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialUpper
public import RemovableSingularityLean.Weights.InitialLower
import Mathlib.Tactic.Linarith

/-!
# Subexponential normalization of the initial density

§6. One strictly increasing sequence works for every fixed
positive smoothing parameter and every positive exponential loss.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem initial_normalizers {S : Set E3} {α : ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hb : IsBoundedUnder (· ≤ ·) atTop (dyadicRate (growthArea S)))
    (ha : limsup (dyadicRate (growthArea S)) atTop = α) (hα : 0 < α) (hα' : α < 1) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → ∀ᶠ i in atTop,
        let M := initialScale (j i)
        IntegrableOn (initialKernel α ε M) (S ∩ initialBand M 0) μ ∧
        0 < initialMass S α ε M ∧
        exp (-γ * M) ≤ (initialMass S α ε M)⁻¹ ∧
        (initialMass S α ε M)⁻¹ ≤ exp (γ * M) := by
  obtain ⟨j,hj,ht,hl⟩ := initial_scales hb ha hα
  refine ⟨j,hj,ht,?_⟩
  intro ε he γ hg
  have hm := initial_scale_top.comp hj.tendsto_atTop
  have hg' := half_pos hg
  filter_upwards [hm.eventually (initial_upper hs hp hb ha hα' he.le hg 0),
    hl _ hg', hm.eventually (eventually_gt_atTop (2 * log 2)),
    (hm.const_mul_atTop hg').eventually (eventually_ge_atTop (2 * ε))] with i hu hlow hj' hε
  intro M
  obtain ⟨hi,hU⟩ := hu (initialBand M 0) 0 (initial_band_measurable _ _) (Subset.refl _)
    (fun _ _ => abs_nonneg _)
  have hlo := initial_lower (hα'.le.trans one_le_two) he.le hj'
    ((exp_pos _).trans_le hlow) hi
  have hL : exp (-(γ * M)) ≤ initialMass S α ε M := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hlow (exp_pos _).le).trans hlo)
    rw [← exp_add]
    apply exp_le_exp.mpr
    change 2 * ε ≤ γ / 2 * M at hε
    linarith only [hε]
  have hpos := (exp_pos _).trans_le hL
  have hU' : initialMass S α ε M ≤ exp (γ * M) := by
    rw [mul_zero,sub_zero] at hU
    exact hU
  refine ⟨hi,hpos,?_,?_⟩
  · rw [neg_mul,exp_neg]
    exact inv_anti₀ hpos hU'
  · simpa only [exp_neg,inv_inv] using (inv_anti₀ (exp_pos _) hL)

end RemovableSingularityLean.Weights
