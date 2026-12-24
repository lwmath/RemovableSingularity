/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPullback
public import RemovableSingularityLean.Weights.BandRetract
public import RemovableSingularityLean.Weights.BandRegular
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The scaled surface gradient of a chart function

§6. Use a retraction whose derivative
is the tangent projection at the base point, and the Riesz
representative scaled by the distance to the puncture.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}

@[expose] noncomputable def bandRaise (x : E3) : (Form) →L[ℝ] E3 :=
  ‖x‖ • (toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[expose] noncomputable def bandR (S : Set E3) (x : E3) : E3 :=
  ‖x‖ • gapBaseGradient S (fun z => log ‖z‖) x

@[expose] noncomputable def bandZ (S : Set E3) (W : E3 → ℝ) (θ : ℝ) (x : E3) : E3 :=
  ‖x‖ • gapBaseGradient S (fun z => log (W z)) x - θ • bandR S x

theorem band_raise_inner (x v : E3) : bandRaise x (innerSL ℝ v) = ‖x‖ • v :=
  congrArg (‖x‖ • ·) ((toDual ℝ E3).symm_apply_apply v)

theorem band_regular_within (hs : embedded_surface S) (hx : x ∈ S) (h0 : 0 < ‖x‖)
    (hw : bandRegular E3 S U W) (hu : x ∈ U) :
    DifferentiableWithinAt ℝ W S x := by
  obtain ⟨p,hpx,hc,hm,he,_⟩ := band_retract hs hx h0
  have hh := hw p x hc hm (hpx.symm ▸ hu)
  refine (hh.differentiableAt one_ne_zero).differentiableWithinAt.congr_of_eventuallyEq_of_mem
    ?_ hx
  exact he.mono fun _ h => congrArg W h.symm

theorem band_raise_surface (hs : embedded_surface S) (hpx : p x = x)
    (hm : ∀ᶠ z in 𝓝 x, p z ∈ S) (he : ∀ᶠ z in 𝓝[S] x, p z = z)
    (hd : HasFDerivAt p (svProj (gapBaseNormal S x x)) x)
    {f : E3 → ℝ} {A : Form} (hf : HasFDerivAt (fun z => f (p z)) A x) :
    bandRaise x A = ‖x‖ • gapBaseGradient S f x := by
  have hx : x ∈ S := hpx ▸ hm.self_of_nhds
  have hw : DifferentiableWithinAt ℝ f S x :=
    hf.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq_of_mem
      (he.mono fun _ h => congrArg f h.symm) hx
  have h := band_pullback_proj hs hd.differentiableAt hm (f := f) (by rwa [hpx])
    (by rw [hpx,hd.fderiv])
  rw [hf.unique h,hpx,band_raise_inner]

end RemovableSingularityLean.Weights
