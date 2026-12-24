/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandIntervalFixed
public import RemovableSingularityLean.Weights.BandEndpointDerivative

/-!
# The two endpoint terms in a moving bias integral
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {U : Set E3} {x : E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ} {A B : Form}

theorem band_interval_derivative (hU : U ∈ 𝓝 x) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 f.uncurry (U ×ˢ I₀))
    (ha : HasFDerivAt a A x) (hb : HasFDerivAt b B x)
    (hra : ∀ z, a z ∈ I₀) (hrb : ∀ z, b z ∈ I₀) (hab : ∀ z, a z ≤ b z) :
    let df := fun r => fderiv ℝ (fun z => f z r) x
    HasFDerivAt (fun z => ∫ v in Ioc (a z) (b z), f z v)
      ((∫ v in Ioc (a x) (b x), df v) + f x (b x) • B - f x (a x) • A) x := by
  intro df
  have hd := (band_interval_fixed hU ho hc (hra x) (hrb x)).2
  have h₁ := band_endpoint_derivative hU hc.continuousOn ha hra
  have h₂ := band_endpoint_derivative hU hc.continuousOn hb hrb
  refine ((hd.add h₂).sub h₁).congr_of_eventuallyEq ?_
  filter_upwards [hU] with z hz
  have hz' : ContinuousOn (f z) I₀ :=
    hc.continuousOn.comp (f := fun t : ℝ => (z,t)) (continuous_const.prodMk continuous_id).continuousOn
      fun _ h => ⟨hz,h⟩
  dsimp only [Pi.sub_apply,Pi.add_apply]
  rw [← intervalIntegral.integral_of_le (hab z),← intervalIntegral.integral_of_le (hab x)]
  exact band_interval_split hz' (hra x) (hrb x) (hra z) (hrb z)

end RemovableSingularityLean.Weights
