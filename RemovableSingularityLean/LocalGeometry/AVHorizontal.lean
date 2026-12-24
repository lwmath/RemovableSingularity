/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVHorizontalWeight
public import RemovableSingularityLean.Foundations.HorizontalExtension
import RemovableSingularityLean.LocalGeometry.AVHorizontalChain
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import Mathlib.Tactic.Ring

/-!
# The anisotropic first variation tensor in coordinates

§2. After restoring the volume factor the Euclidean
cofactor formula gives the horizontal derivative and the contraction
of the anisotropic tensor with the covariant derivative.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Filter Set Topology RemovalCriteria
open scoped Bundle ContDiff Manifold RealInnerProductSpace

local notation "End₃" => E3 →L[ℝ] E3

open CovariantDerivative

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "T" => TangentSpace I₃

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => T x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → T x → ℝ} {y z : E3}
  (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)

include he hs

/-- The directional derivative in a chart has the intrinsic first variation
form, with the volume density of the inverse chart as overall factor. -/
theorem av_horizontal (hG : elliptic_integrand G) (hy : y ∈ e.target) (hz : z ≠ 0)
    (u : E3) (L : End₃) (A : T (e.symm y) →L[ℝ] T (e.symm y))
    (ha : ∀ v, A (chartLift e y v) = chartLift e y (L v + chartConnection e y u v)) :
    fderiv ℝ (chartIntegrand e G) (y,z) (u,cofactorRate L z) =
      chartWeight e y * (horizontal 0 (fun x v _ => G x v) (e.symm y)
        (chartNormal e y z) (fun _ => chartLift e y u) +
        (LinearMap.trace ℝ _ A.toLinearMap * G (e.symm y) (chartNormal e y z) -
          fderiv ℝ (G (e.symm y)) (chartNormal e y z) (A.adjoint (chartNormal e y z)))) := by
  have hn : chartNormal e y z ≠ 0 := fun h =>
    hz ((chartNormal_bijective he hs hy).1 (h.trans (map_zero _).symm))
  obtain ⟨hd,h⟩ := av_chain he hs hG hy hn u L A ha
  have hw := (contDiffAt_chartWeight he hs hy).differentiableAt (by decide)
  have hw' := hw.hasFDerivAt.comp (f := Prod.fst) (y,z) hasFDerivAt_fst
  have hf := hw'.mul hd.hasFDerivAt
  change HasFDerivAt (chartIntegrand e G) _ (y,z) at hf
  rw [hf.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h,
    ContinuousLinearMap.comp_apply,
    show (ContinuousLinearMap.fst ℝ E3 E3) (u,cofactorRate L z) = u from rfl, av_chart_weight he hs hy,
    av_chart_trace he hs hy u L A ha]
  simp only [Function.comp_apply]
  ring

end RemovableSingularityLean.LocalGeometry
