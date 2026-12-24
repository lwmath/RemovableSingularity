/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVAreaWindow
import RemovableSingularityLean.LocalGeometry.AVCompact

/-!
# Finiteness of the deformed energy on a window

§2. On planes over the closure of the window, continuity
bounds both the tangential Jacobian and the unoriented integrand.
The original measure needs finite mass only inside the window.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped InnerProductSpace RealInnerProductSpace

open Bundle NormedSpace
open scoped Bundle ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

open MeasureTheory Set
variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
    [MeasurableSpace N] [BorelSpace N] {W : Set N}
    {G : (x : N) → TangentSpace I₃ x → ℝ} {F : (x : N) → PlaneAt x → ℝ}

omit [MeasurableSpace N] [BorelSpace N] in
private theorem av_window_bound (hk : IsCompact (closure W)) {f : AVPlane N → ℝ}
    (hf : Continuous f) : ∃ C : ℝ, ∀ P : AVPlane N, P.base ∈ W → ‖f P‖ ≤ C := by
  obtain ⟨C,hC⟩ := (av_compact hk).exists_bound_of_continuousOn
    (hf.comp av_forget_continuous).continuousOn
  refine ⟨C,fun P hp => ?_⟩
  have h := hC (avRep P) (subset_closure hp)
  rw [Function.comp_apply, av_forget_rep] at h
  exact h

theorem av_push_mass
    (φ : N → N) (V : Measure (AVPlane N))
    (hi : ∀ x, Function.Bijective (mfderiv I₃ I₃ φ x))
    (hI : Continuous (avImage φ)) (hJ : Continuous (avJac φ))
    (hW : MeasurableSet W) (hk : IsCompact (closure W))
    (hm : V {P : AVPlane N | P.base ∈ W} < ⊤)
    (hw : ∀ x, φ x ∈ W ↔ x ∈ W) :
    avPush φ V {P : AVPlane N | P.base ∈ W} < ⊤ := by
  let S := {P : AVPlane N | P.base ∈ W}
  have hs : MeasurableSet S := av_base_continuous.measurable hW
  have hpre : avImage φ ⁻¹' S = S := by
    ext P
    change (avImage φ P).base ∈ W ↔ P.base ∈ W
    rw [avImage_base φ P (hi _), hw]
  obtain ⟨C,hC⟩ := av_window_bound hk hJ
  change avPush φ V S < ⊤
  rw [avPush, Measure.map_apply hI.measurable hs, hpre, withDensity_apply _ hs]
  apply lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => ENNReal.ofReal C) hs ?_)
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm
  · intro P hp
    exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC P hp))

theorem av_plane_integrable (hG : elliptic_integrand G) (he : extends_plane_integrand G F)
    (V : Measure (AVPlane N)) (hW : MeasurableSet W) (hk : IsCompact (closure W))
    (hm : V {P : AVPlane N | P.base ∈ W} < ⊤) :
    IntegrableOn (fun P : AVPlane N => F P.base P.plane) {P | P.base ∈ W} V := by
  have hc := av_plane_continuous hG he
  obtain ⟨C,hC⟩ := av_window_bound hk hc
  refine IntegrableOn.of_bound hm hc.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' (av_base_continuous.measurable hW)).mpr
    (Filter.Eventually.of_forall hC)

theorem av_push_finite (hG : elliptic_integrand G) (he : extends_plane_integrand G F)
    (φ : N → N) (V : Measure (AVPlane N))
    (hi : ∀ x, Function.Bijective (mfderiv I₃ I₃ φ x))
    (hI : Continuous (avImage φ)) (hJ : Continuous (avJac φ))
    (hW : MeasurableSet W) (hk : IsCompact (closure W))
    (hm : V {P : AVPlane N | P.base ∈ W} < ⊤)
    (hw : ∀ x, φ x ∈ W ↔ x ∈ W) :
    IntegrableOn (fun P : AVPlane N => F P.base P.plane) {P | P.base ∈ W} (avPush φ V) :=
  av_plane_integrable hG he _ hW hk (av_push_mass φ V hi hI hJ hW hk hm hw)

end RemovableSingularityLean.LocalGeometry
