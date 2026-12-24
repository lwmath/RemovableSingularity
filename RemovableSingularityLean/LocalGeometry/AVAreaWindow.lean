/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVAreaPush
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Localization of pushed varifold energy

§2. On a window preserved by the spatial map, the pushforward
energy is an integral over the original planes based in the same window.
No finiteness of the measure on the full Grassmann bundle is required.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped InnerProductSpace RealInnerProductSpace

open Bundle NormedSpace
open scoped Bundle ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

open MeasureTheory
variable {G : (x : N) → TangentSpace I₃ x → ℝ} {F : (x : N) → PlaneAt x → ℝ}

theorem av_plane_continuous
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
    (hG : elliptic_integrand G) (he : extends_plane_integrand G F) :
    Continuous (fun P : AVPlane N => F P.base P.plane) := by
  apply continuous_coinduced_dom.mpr
  have hc : Continuous (fun p : AVUnit N => G p.val.1 p.val.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    have hn : p.val.2 ≠ 0 := norm_ne_zero_iff.mp (p.property.trans_ne one_ne_zero)
    have hg : ContinuousAt (fun q : TangentBundle I₃ N => G q.1 q.2) p.val :=
      (hG.2.1 _ _ hn).continuousAt
    exact hg.comp continuousAt_subtype_val
  convert hc using 1
  exact funext fun p => (he.unit p.val.1 p.val.2 p.property).symm

theorem av_push_window [MeasurableSpace N] [BorelSpace N]
    (he : extends_plane_integrand G F) (φ : N → N) (V : Measure (AVPlane N))
    (hi : ∀ x, Function.Bijective (mfderiv I₃ I₃ φ x))
    (hI : Measurable (avImage φ)) (hJ : Measurable (avJac φ))
    (hF : Measurable (fun P : AVPlane N => F P.base P.plane))
    {W : Set N} (hW : MeasurableSet W) (hw : ∀ x, φ x ∈ W ↔ x ∈ W) :
    (∫ P in {P : AVPlane N | P.base ∈ W}, F P.base P.plane ∂avPush φ V) =
      ∫ P in {P : AVPlane N | P.base ∈ W},
        G (φ P.base) (avArea (mfderiv I₃ I₃ φ P.base) (avRep P).val.2) ∂V := by
  let S := {P : AVPlane N | P.base ∈ W}
  have hs : MeasurableSet S := av_base_continuous.measurable hW
  rw [← integral_indicator hs, av_push_integral φ V hI hJ (hF.indicator hs),
    ← integral_indicator hs]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun P => ?_
  have h : avImage φ P ∈ S ↔ P ∈ S := by
    change (avImage φ P).base ∈ W ↔ P.base ∈ W
    rw [avImage_base φ P (hi _), hw]
  dsimp only
  by_cases hp : P ∈ S
  · rw [Set.indicator_of_mem (h.mpr hp), Set.indicator_of_mem hp]
    exact av_image_energy he φ P (hi _)
  · rw [Set.indicator_of_notMem (mt h.mp hp), Set.indicator_of_notMem hp, mul_zero]

end RemovableSingularityLean.LocalGeometry
