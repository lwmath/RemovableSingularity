/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialNormalizers
public import RemovableSingularityLean.Weights.InitialMeasure
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith

/-!
# Probability and exponential tails in the radial measure

§6. Keep the same normalization on any fixed enlargement
of the band and estimate the mass on arbitrary measurable subsets.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open LocalGeometry

theorem initial_probability {S : Set E3} {α ε M : ℝ} (hs : embedded_surface S)
    (hi : IntegrableOn (initialKernel α ε M) (S ∩ initialBand M 0) μ)
    (hpos : 0 < initialMass S α ε M) :
    IntegrableOn (initialWeight S α ε M) (S ∩ initialBand M 0) radialMeasure ∧
    (∫ x in S ∩ initialBand M 0, initialWeight S α ε M x ∂radialMeasure) = 1 := by
  obtain ⟨hit,h⟩ := initial_measure (S := S)
    ((measurableSet_gap_surface hs).inter (initial_band_measurable M 0)) (fun _ hx => hx.2.1) hi
  exact ⟨hit,h.trans (inv_mul_cancel₀ hpos.ne')⟩

theorem initial_tail {S : Set E3} {α ε : ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hb : IsBoundedUnder (· ≤ ·) atTop (dyadicRate (growthArea S)))
    (ha : limsup (dyadicRate (growthArea S)) atTop = α) (hα : α < 1)
    (he : 0 < ε) (b : ℝ) :
    ∀ᶠ M : ℝ in atTop, 0 < initialMass S α ε M →
      (initialMass S α ε M)⁻¹ ≤ exp (ε / 40 * M) →
      ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M b →
        IntegrableOn (initialWeight S α ε M) (S ∩ A) radialMeasure ∧
        ∀ d : ℝ, (∀ x ∈ A, d ≤ |logRadius x - M|) →
          (∫ x in S ∩ A, initialWeight S α ε M x ∂radialMeasure) ≤
            exp (ε * M / 20 - ε * d) := by
  filter_upwards [initial_upper hs hp hb ha hα he.le (show 0 < ε / 40 by positivity) b]
    with M hu
  intro hpos hc A hm hA
  obtain ⟨hi,h⟩ := initial_measure (S := S) ((measurableSet_gap_surface hs).inter hm)
    (fun _ hx => (hA hx.2).1) (hu A 0 hm hA (fun _ _ => abs_nonneg _)).1
  refine ⟨hi,?_⟩
  intro d hd
  rw [h]
  refine (mul_le_mul_of_nonneg_left (hu A d hm hA hd).2 (inv_pos.mpr hpos).le).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end RemovableSingularityLean.Weights
