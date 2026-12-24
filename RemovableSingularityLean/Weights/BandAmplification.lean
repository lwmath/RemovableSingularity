/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCoreNext
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Accumulation of the preceding weight bounds

§6. The next domain lies inside the preceding core.
Keep the sum of the actual lengths until the end estimate.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory RemovalCriteria
open scoped RealInnerProductSpace ContDiff
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {W V : E3 → ℝ} {k φ : ℝ → ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {M η ε B C K D H τ J c α : ℝ}

theorem band_amplification {W₀ : E3 → ℝ}
    (hsub : countDomain S M δ (i+1) ⊆ countCore S M δ i) (hD : 0 ≤ D)
    (hprev : ∀ x ∈ countDomain S M δ i, W x ≤
        D ^ i * exp (c * (∑ l ∈ Finset.range i, δ (l+1)) * M) * W₀ x)
    (hstep : ∀ x ∈ countDomain S M δ (i+1),
      0 ≤ V x ∧ V x ≤ D * exp (c*(δ (i+1)*M)) * W x) :
    ∀ x ∈ countDomain S M δ (i+1), 0 ≤ V x ∧ V x ≤
      D ^ (i+1) * exp (c * (∑ l ∈ Finset.range (i+1), δ (l+1)) * M) * W₀ x := by
  intro x hx
  obtain ⟨hp,hq⟩ := hstep x hx
  have hh := hprev x (count_core_subset S M δ i (hsub hx))
  refine ⟨hp,(hq.trans (mul_le_mul_of_nonneg_left hh (by positivity))).trans_eq ?_⟩
  rw [Finset.sum_range_succ,pow_succ,mul_add,add_mul,exp_add]
  rw [mul_assoc c (δ (i+1)) M]
  ring

end RemovableSingularityLean.Weights
