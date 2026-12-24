/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVAreaImage
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Pushforward of a varifold

§2. First weight the source measure by the tangential Jacobian,
then push this weighted measure forward on the Grassmann bundle. For an
absolutely homogeneous extension the energy is the integral on the source
evaluated on the transported area vectors.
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
open scoped ENNReal

/-- Pushforward including the tangential Jacobian. -/
@[expose] noncomputable def avPush (φ : N → N) (V : Measure (AVPlane N)) :
    Measure (AVPlane N) :=
  Measure.map (avImage φ) (V.withDensity fun P => ENNReal.ofReal (avJac φ P))

theorem av_push_integral (φ : N → N) (V : Measure (AVPlane N))
    (hI : Measurable (avImage φ)) (hJ : Measurable (avJac φ))
    {f : AVPlane N → ℝ} (hf : Measurable f) :
    (∫ P, f P ∂avPush φ V) = ∫ P, avJac φ P * f (avImage φ P) ∂V := by
  rw [avPush, integral_map_of_stronglyMeasurable hI hf.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hJ.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (avJac_nonneg φ _), smul_eq_mul]

theorem av_push_energy {G : (x : N) → TangentSpace I₃ x → ℝ} {F : (x : N) → PlaneAt x → ℝ}
    (he : extends_plane_integrand G F) (φ : N → N) (V : Measure (AVPlane N))
    (hi : ∀ x, Function.Bijective (mfderiv I₃ I₃ φ x))
    (hI : Measurable (avImage φ)) (hJ : Measurable (avJac φ))
    (hF : Measurable (fun P : AVPlane N => F P.base P.plane)) :
    (∫ P, F P.base P.plane ∂avPush φ V) =
      ∫ P, G (φ P.base) (avArea (mfderiv I₃ I₃ φ P.base) (avRep P).val.2) ∂V := by
  rw [av_push_integral φ V hI hJ hF]
  exact integral_congr_ae (Filter.Eventually.of_forall fun P => av_image_energy he φ P (hi _))

end RemovableSingularityLean.LocalGeometry
