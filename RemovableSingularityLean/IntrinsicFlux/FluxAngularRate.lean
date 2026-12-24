/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowOrthogonal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Angular velocity paired with the position variation

Differentiate the angular Gram identity in the radial variable.
The position variation is tangent, so the covariant derivative
may be paired with it using the ambient velocity variation.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

theorem flux_angular_rate {S U : Set E3} {F : ℝ × ℝ → E3 × E3} {I : Set ℝ}
    {t m : ℝ} {j : ℝ → ℝ} (hF : MassFlowOn S F I) (hI : IsOpen I)
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U) (ht : t ∈ I) (θ : ℝ)
    (hj : HasDerivAt j m t)
    (hgram : ∀ᶠ r in 𝓝 t, let W := (massAngular F (r, θ)).1
      ⟪W, W⟫ = j r ^ 2) :
    ⟪(massAngular F (t, θ)).2, (massAngular F (t, θ)).1⟫ = m * j t := by
  obtain ⟨c, hc, _⟩ := MassChart.exists_at hs hp ho
    (show (F (t, θ)).1 ∈ S from (hF t ht θ).1.1)
  obtain ⟨hw, _, A, _, hA, _, h⟩ := c.pair_deriv hI hF ht hc
  have he : ⟪A, (massPair S F (t, θ)).1⟫ =
      ⟪(massAngular F (t, θ)).2, (massAngular F (t, θ)).1⟫ :=
    (h _ hw).1.trans (c.part_inner hc hw _)
  have hd := (hA.inner ℝ hA).unique ((hj.fun_pow 2).congr_of_eventuallyEq hgram)
  rw [real_inner_comm A _, he] at hd
  norm_num at hd
  linarith only [hd]

end RemovableSingularityLean.IntrinsicFlux
