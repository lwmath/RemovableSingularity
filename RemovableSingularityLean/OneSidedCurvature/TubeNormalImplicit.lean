/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Regularity of a selected transverse height

§2 and §6. Local uniqueness identifies the selected height
with the implicit function at every transverse point.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_normal_implicit {R : Plane × ℝ → ℝ} {t : Plane → ℝ} {x : Plane}
    {k : ℕ∞ω} (hn : k ≠ 0) (hR : ContDiffAt ℝ k R (x,t x))
    (hzero : R (x,t x) = 0) (huniq : ∀ᶠ z in 𝓝 (x,t x), R z = 0 → z.2 = t z.1)
    {d : ℝ} (hd : d ≠ 0) (hdr : HasDerivAt (fun s => R (x,s)) d (t x)) :
    ContDiffAt ℝ k t x := by
  have hi : (fderiv ℝ R (x,t x) ∘L ContinuousLinearMap.inr ℝ Plane ℝ).IsInvertible := by
    have hu : HasFDerivAt (fun s : ℝ => (x,s)) (ContinuousLinearMap.inr ℝ Plane ℝ) (t x) :=
      (hasFDerivAt_const x (t x) (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
    exact ⟨_,(hdr.hasFDerivAt_equiv hd).unique
      ((hR.differentiableAt hn).hasFDerivAt.comp (t x) hu)⟩
  let f := hR.implicitFunction hn hi
  have hf : ContDiffAt ℝ k f x := hR.contDiffAt_implicitFunction hn hi
  have hfx : f x = t x := hR.implicitFunction_apply_self hn hi
  have hlim : Tendsto (fun z => (z,f z)) (𝓝 x) (𝓝 (x,t x)) := by
    rw [← hfx]
    exact continuousAt_id.prodMk hf.continuousAt
  have hsol : t =ᶠ[𝓝 x] f := by
    filter_upwards [hlim.eventually huniq,hR.eventually_apply_implicitFunction hn hi]
      with z hz he
    exact (hz (he.trans hzero)).symm
  exact hf.congr_of_eventuallyEq hsol

end RemovableSingularityLean.OneSidedCurvature
