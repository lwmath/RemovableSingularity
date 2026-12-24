/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFMeasure
public import RemovableSingularityLean.LocalGeometry.SFTangentJacobian

/-!
# Transport of the surface varifold

§2. First push the Gauss map through the Jacobian weight.
Then use change of variables on the base to express the new varifold
as a graph over the actual image, including for C¹ deformations.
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

/-- Tangent-plane map on the deformed surface, via the inverse deformation. -/
@[expose] noncomputable def sfMoved (hs : embedded_surface S) (φ ψ : N → N) (y : N) : AVPlane N :=
  avImage φ (sfGauss hs (ψ y))

omit [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N] [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N] in
theorem sf_preimage (S : Set N) (hw : ∀ x, φ x ∈ W ↔ x ∈ W) :
    φ '' (S ∩ W) = φ '' S ∩ W := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,(hw x).mpr hx.2⟩
  · rintro ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,⟨hx,(hw x).mp hy⟩,rfl⟩

theorem sf_moved_measurable (hs : embedded_surface S) (hW : MeasurableSet W)
    (hψ : ContMDiff I₃ I₃ 1 ψ) (hl : Function.LeftInverse ψ φ) (hr : Function.RightInverse ψ φ)
    (hI : Continuous (avImage φ)) :
    MeasurableSet (φ '' S ∩ W) ∧ AEMeasurable (sfMoved hs φ ψ)
      ((surfaceMeasure N).restrict (φ '' S ∩ W)) := by
  have he : φ '' S = ψ ⁻¹' S := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; simpa only [mem_preimage,hl y] using hy,
      fun h => ⟨ψ x,h,hr x⟩⟩
  rw [he]
  have hm := (hψ.continuous.measurable (sf_measurable hs)).inter hW
  exact ⟨hm,(hI.comp_continuousOn ((sf_gauss_continuous hs).comp
    hψ.continuous.continuousOn (show MapsTo ψ (ψ ⁻¹' S ∩ W) S from fun _ hx => hx.1))).aemeasurable hm⟩

theorem sf_transport (hs : embedded_surface S) (hW : MeasurableSet W)
    (hφ : ContMDiff I₃ I₃ 1 φ) (hψ : ContMDiff I₃ I₃ 1 ψ)
    (hl : Function.LeftInverse ψ φ) (hr : Function.RightInverse ψ φ)
    (hd : ∀ x, Function.Bijective (mfderiv I₃ I₃ φ x))
    (hI : Continuous (avImage φ)) (hJ : Continuous (avJac φ))
    (hw : ∀ x, φ x ∈ W ↔ x ∈ W)
    (ha : Measure.map φ (((surfaceMeasure N).restrict (S ∩ W)).withDensity (sfWeight hs φ)) =
      (surfaceMeasure N).restrict (φ '' (S ∩ W))) :
    (avPush φ (sfSurface hs)).restrict {P : AVPlane N | P.base ∈ W} =
      Measure.map (sfMoved hs φ ψ) ((surfaceMeasure N).restrict (φ '' S ∩ W)) := by
  let B := {P : AVPlane N | P.base ∈ W}
  have hm : MeasurableSet B := av_base_continuous.measurable hW
  have hp : avImage φ ⁻¹' B = B := by
    ext P
    change (avImage φ P).base ∈ W ↔ P.base ∈ W
    rw [avImage_base φ P (hd _),hw]
  have hg := ((sf_gauss_continuous hs).mono inter_subset_left).aemeasurable
    (μ := surfaceMeasure N) ((sf_measurable hs).inter hW)
  have hc := (sf_moved_measurable hs hW hψ hl hr hI).2
  rw [sf_preimage S hw] at ha
  rw [← ha] at hc ⊢
  rw [avPush,Measure.restrict_map hI.measurable hm,hp,restrict_withDensity hm,
    sf_restrict hs hW,sf_withDensity_map hg hJ.measurable.ennreal_ofReal.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable hI.measurable.aemeasurable
      (hg.mono_ac (withDensity_absolutelyContinuous _ _)),
    AEMeasurable.map_map_of_aemeasurable hc
      hφ.continuous.measurable.aemeasurable]
  · have he : sfMoved hs φ ψ ∘ φ = avImage φ ∘ sfGauss hs := by
      funext x
      simp only [Function.comp_apply,sfMoved,hl x]
    rw [he]
    rfl

end RemovableSingularityLean.LocalGeometry
