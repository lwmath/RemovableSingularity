/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import RemovableSingularityLean.Foundations.Integrand

/-!
# Support of the signed density in the angular test

§4. The ambient test and its tangential derivative vanish
off its closed support, even though the relative derivative need
not be unique in the normal direction.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry
open scoped RealInnerProductSpace ContDiff

@[expose] noncomputable def higherTestDensity (S : Set E3) (V f : E3 → ℝ)
    (L Y : E3 → E3) (η : ℝ) (ψ : E3 → ℝ) (x : E3) : ℝ :=
  V x ^ η * (ψ x * f x + ⟪Y x, (η * ψ x) • L x + gapBaseGradient S ψ x⟫)

theorem higher_test_vanish {S : Set E3} {V f : E3 → ℝ} {L Y : E3 → E3}
    {η : ℝ} {ψ : E3 → ℝ} {x : E3} (hx : x ∉ tsupport ψ) :
    higherTestDensity S V f L Y η ψ x = 0 := by
  have h : ψ =ᶠ[𝓝 x] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hx
  simp [higherTestDensity, image_eq_zero_of_notMem_tsupport hx, gapBaseGradient,
    gapTangentialGradient, gradientWithin, h.fderivWithin_eq_of_nhds]

end RemovableSingularityLean.OneSidedCurvature
