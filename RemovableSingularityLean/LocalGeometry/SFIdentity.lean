/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFTransport
public import RemovableSingularityLean.LocalGeometry.SFGlue
public import RemovableSingularityLean.LocalGeometry.AVWindow

/-!
# Geometric energy of the deformed surface

§2. Identify the integral over the transported varifold
with the actual energy of the image. Only C¹ regularity of the image
and the inverse deformation is needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle
open scoped Bundle Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {e : OpenPartialHomeomorph N E3}
  {X : (x : N) → TangentSpace I₃ x} {Φ : ℝ → N → N} {ε : ℝ}
  {S V W : Set N} {φ ψ : N → N}
  {F : (x : N) → PlaneAt x → ℝ}
open MeasureTheory
open scoped ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)
variable [MeasurableSpace N] [BorelSpace N]
variable [IsRiemannianManifold I₃ N]

theorem sf_push
    (hs : embedded_surface S) (hp : proper_in S V)
    (hc : IsCompact (closure W)) (hw' : closure W ⊆ V) (hW : MeasurableSet W)
    (hφ : ContMDiff I₃ I₃ 1 φ) (hψ : ContMDiff I₃ I₃ 1 ψ)
    (hl : Function.LeftInverse ψ φ) (hr : Function.RightInverse ψ φ)
    (hd : ∀ x, Function.Bijective (mfderiv I₃ I₃ φ x))
    (hI : Continuous (avImage φ)) (hJ : Continuous (avJac φ))
    (hw : ∀ x, φ x ∈ W ↔ x ∈ W) :
    (avPush φ (sfSurface hs)).restrict {P : AVPlane N | P.base ∈ W} =
      Measure.map (sfMoved hs φ ψ) ((surfaceMeasure N).restrict (φ '' S ∩ W)) := by
  have hm := (sf_moved_measurable hs hW hψ hl hr hI).1
  rw [← sf_preimage S hw] at hm
  exact sf_transport hs hW hφ hψ hl hr hd hI hJ hw
    (sf_area hs hp hc hw' hW hφ hl.injective hd hJ hm)

theorem sf_image_energy (hG : elliptic_integrand G) (he : extends_plane_integrand G F)
    (hs : embedded_surface S) (hp : proper_in S V)
    (hc : IsCompact (closure W)) (hw' : closure W ⊆ V) (hW : MeasurableSet W)
    (hφ : ContMDiff I₃ I₃ 1 φ) (hψ : ContMDiff I₃ I₃ 1 ψ)
    (hl : Function.LeftInverse ψ φ) (hr : Function.RightInverse ψ φ)
    (hd : ∀ x, Function.Bijective (mfderiv I₃ I₃ φ x))
    (hI : Continuous (avImage φ)) (hJ : Continuous (avJac φ))
    (hw : ∀ x, φ x ∈ W ↔ x ∈ W) :
    has_energy G (φ '' S) W (∫ P in {P : AVPlane N | P.base ∈ W},
      F P.base P.plane ∂avPush φ (sfSurface hs)) := by
  have hm : sfSurface hs {P : AVPlane N | P.base ∈ W} < ⊤ := by
    rw [sf_mass hs hW]
    exact sf_finite hs hp hc hw'
  have hi := av_push_finite hG he φ _ hd hI hJ hW hc hm hw
  obtain ⟨hm',hg⟩ := sf_moved_measurable hs hW hψ hl hr hI
  have hf := (av_plane_continuous hG he).aestronglyMeasurable
    (μ := Measure.map (sfMoved hs φ ψ) ((surfaceMeasure N).restrict (φ '' S ∩ W)))
  rw [IntegrableOn,sf_push hs hp hc hw' hW hφ hψ hl hr hd hI hJ hw,
    integrable_map_measure hf hg] at hi
  rw [sf_push hs hp hc hw' hW hφ hψ hl hr hd hI hJ hw,integral_map hg hf]
  refine ⟨hm',_,hi,?_,rfl⟩
  rintro _ ⟨⟨x,hx,rfl⟩,_⟩
  change surface_density G (φ '' S) (φ x)
    ((fun P : AVPlane N => F P.base P.plane) (avImage φ (sfGauss hs (ψ (φ x)))))
  rw [hl x,sf_gauss hs hx]
  exact sf_image_density he hs hx hl.injective hφ.contMDiffAt hψ.contMDiffAt
    (Eventually.of_forall hr) (hd x)

end RemovableSingularityLean.LocalGeometry
