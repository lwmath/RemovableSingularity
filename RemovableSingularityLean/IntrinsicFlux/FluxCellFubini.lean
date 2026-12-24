/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini's theorem on a stopped fan

§5. Integrate the indicator of the cell in the radial
variable first. Its sections are exactly the half-open ray intervals
over the angular range and empty elsewhere.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory

local notation "Q" => ℝ × ℝ

theorem flux_cell_fubini {D : Set Q} {a c d : ℝ} {T : ℝ → ℝ} {W : Q → ℝ}
    (hD : MeasurableSet D) (hcd : c ≤ d) (hθ : ∀ q ∈ D, q.2 ∈ Ioc c d)
    (hsec : ∀ θ ∈ Ioc c d, a ≤ T θ ∧ {t | (t,θ) ∈ D} = Ioc a (T θ))
    (hi : IntegrableOn W D) :
    (∫ q in D, W q) = ∫ θ in c..d, ∫ t in a..T θ, W (t,θ) := by
  have hw : Integrable (D.indicator W) (volume.prod volume) := (integrable_indicator_iff hD).mpr hi
  rw [← integral_indicator hD, Measure.volume_eq_prod, integral_prod_symm _ hw,
    intervalIntegral.integral_of_le hcd, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with θ
  have hs : MeasurableSet {t | (t,θ) ∈ D} := hD.preimage (measurable_id.prodMk measurable_const)
  have he : (∫ t, D.indicator W (t,θ)) = ∫ t in {t | (t,θ) ∈ D}, W (t,θ) := by
    rw [← integral_indicator hs]
    rfl
  by_cases h : θ ∈ Ioc c d
  · rw [he, indicator_of_mem h, intervalIntegral.integral_of_le (hsec θ h).1, (hsec θ h).2]
  have hempty : {t | (t,θ) ∈ D} = ∅ := eq_empty_of_forall_notMem fun _ ht => h (hθ _ ht)
  rw [he, hempty, setIntegral_empty, indicator_of_notMem h]

end RemovableSingularityLean.IntrinsicFlux
