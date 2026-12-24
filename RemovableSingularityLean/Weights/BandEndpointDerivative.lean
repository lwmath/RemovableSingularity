/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandEndpointProduct
public import RemovableSingularityLean.Weights.BandEndpointMean

/-!
# Moving one endpoint at a time

§6. The length of the interval vanishes at the base point.
Only continuity of its mean is needed in the product rule.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {U : Set E3} {x : E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ} {A B : Form}

theorem band_endpoint_derivative (hU : U ∈ 𝓝 x) (hc : ContinuousOn f.uncurry (U ×ˢ I₀))
    (ha : HasFDerivAt a A x) (hr : ∀ z, a z ∈ I₀) :
    HasFDerivAt (fun z => ∫ v in a x..a z, f z v) (f x (a x) • A) x := by
  let g := fun z => ∫ t in (0:ℝ)..1, f z ((a z - a x)*t + a x)
  have hg : ContinuousAt g x := band_endpoint_mean hU hc ha.continuousAt hr
  have he : g x = f x (a x) := by
    simp [g,intervalIntegral.integral_const]
  have hd := band_endpoint_product (ha.sub_const (a x)) hg (sub_self _)
  rw [he] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  dsimp only [g]
  rw [← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_add,mul_zero,zero_add,mul_one,
    sub_add_cancel]

end RemovableSingularityLean.Weights
