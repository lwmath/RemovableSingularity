/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation of the three scales

§6. Use the fixed exponents 1/1000 and 1/20.
The last limit uses the next level, including the extra level
after the last count.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real
open scoped Topology

@[expose] noncomputable def bandCutoff (L : ℝ) : ℝ := exp (-(1/1000) * L)

@[expose] noncomputable def bandLength (L : ℝ) : ℝ := exp (-(1/20) * L)

@[expose] noncomputable def bandIntermediate (L : ℝ) : ℝ :=
  √(bandCutoff L * bandLength L)

theorem band_intermediate (L : ℝ) :
    bandIntermediate L = exp (-((1/1000 + 1/20)/2) * L) := by
  rw [bandIntermediate,bandCutoff,bandLength,← exp_add,← exp_half]
  congr 1
  ring

private theorem band_exp_decay {u : ℝ} (hu : 0 < u) :
    Tendsto (fun M => exp (-(u * M))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop hu)

theorem band_scale_limits {δ δ' c η ϑ : ℝ}
    (hδ : 0 < δ) (hϑ : 0 < ϑ) (hη : η < 1) (hc : c < (1/1000) * η / 8)
    (hstep : δ' / δ ≤ min (1/4) ((1/1000 + 1/20) * ϑ / 12)) :
    Tendsto (fun M => bandIntermediate (δ*M) / bandCutoff (δ*M)) atTop (𝓝 0) ∧
    Tendsto (fun M => exp (c * (δ*M)) * bandLength (δ*M) / bandIntermediate (δ*M))
      atTop (𝓝 0) ∧
    Tendsto (fun M => bandIntermediate (δ*M) * exp (3 * (δ'*M) / ϑ)) atTop (𝓝 0) := by
  let a := (1/1000 : ℝ)
  let b := (1/20 : ℝ)
  have h₁ : 0 < (b-a)/2 * δ := mul_pos (by unfold a b; norm_num) hδ
  have h₂ : 0 < ((b-a)/2 - c) * δ := by
    refine mul_pos ?_ hδ
    unfold a b
    linarith only [hc,hη]
  have h₃ : 0 < (a+b)/2 * δ - 3 * δ' / ϑ := by
    rw [sub_pos,div_lt_iff₀ hϑ]
    have h := (div_le_iff₀ hδ).mp (hstep.trans (min_le_right _ _))
    unfold a b
    linarith only [h,mul_pos hδ hϑ]
  refine ⟨(band_exp_decay h₁).congr ?_,(band_exp_decay h₂).congr ?_,(band_exp_decay h₃).congr ?_⟩
  · intro M
    rw [band_intermediate,bandCutoff,← exp_sub]
    unfold a b
    congr 1
    ring
  · intro M
    rw [band_intermediate,bandLength,← exp_add,← exp_sub]
    unfold a b
    congr 1
    ring
  · intro M
    rw [band_intermediate,← exp_add]
    unfold a b
    congr 1
    ring

end RemovableSingularityLean.Weights
