/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Curvature and gradients on a relatively open patch

At a point of the patch the two surfaces have exactly the same
defining equations. The base normal chosen from these equations
therefore agrees, as do the relative derivatives.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry

theorem flux_patch_norms {S U : Set E3} {p : E3} (hs : embedded_surface S)
    (hp : p ∈ U) (hu : U ⊆ S) (ho : ∀ z ∈ U, U ∈ 𝓝[S] z) :
    gapBaseCurvature U p = gapBaseCurvature S p ∧
      ∀ f : E3 → ℝ, gapBaseGradient U f p = gapBaseGradient S f p := by
  have he : U =ᶠ[𝓝 p] S := by
    filter_upwards [mem_nhdsWithin_iff_eventually.mp (ho p hp)] with z hz
    exact ⟨fun h => hu h,hz⟩
  have hn : gapBaseNormal U p = gapBaseNormal S p := by
    have hs' := hs p (hu hp)
    have hu' : ∃ f, defines_surface_at 2 f U p := hs'.imp fun _ h => h.congr he.symm
    rw [gapBaseNormal,dite_eq_left hu',gapBaseNormal,dite_eq_left hs']
    have hchoose {P Q : (E3 → ℝ) → Prop} (hP : ∃ f, P f) (hQ : ∃ f, Q f)
        (heq : P = Q) : hP.choose = hQ.choose := by
      subst Q
      rfl
    refine congrArg gapLocalNormal (hchoose hu' hs' ?_)
    exact funext fun _ => propext ⟨fun h => h.congr he,fun h => h.congr he.symm⟩
  simp only [gapBaseCurvature,gapBaseGradient,hn,gapTangentialCurvature,gapTangentialShape,
    gapTangentialGradient,gradientWithin,fderivWithin_congr_set he,and_self,forall_const]

end RemovableSingularityLean.IntrinsicFlux
