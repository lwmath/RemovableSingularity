/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFMeasure
public import RemovableSingularityLean.LocalGeometry.SFTangentPatch
import RemovableSingularityLean.LocalGeometry.SFArea

/-!
# Riemannian area formula on an embedded surface

§2. Equality of measure restrictions on compact patches
passes to their union without any disjointness of parametrizations.
A final restriction gives the desired interior window.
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

theorem sf_finite
    (hs : embedded_surface S) (hp : proper_in S V)
    (hc : IsCompact (closure W)) (hw : closure W ⊆ V) :
    surfaceMeasure N (S ∩ W) < ⊤ := by
  obtain ⟨I,f,k,hI,hf⟩ := sf_cover hs hp hc hw
  refine lt_of_le_of_lt (measure_mono hI) ((measure_biUnion_finset_le I _).trans_lt ?_)
  apply ENNReal.sum_lt_top.mpr
  intro i _
  obtain ⟨_,hk,hi,hf',hd,_⟩ := hf i
  exact sf_image_lt_top hk hi hf' hd

omit [IsRiemannianManifold I₃ N]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)] [IsManifold I₃ ∞ N] [ChartedSpace E3 N] in
private theorem sf_restrict_image (w : N → ℝ≥0∞) {A : Set N} (hA : MeasurableSet A)
    (hφ : Measurable φ) (hi : Function.Injective φ) (hm : MeasurableSet (φ '' A)) :
    (Measure.map φ ((surfaceMeasure N).withDensity w)).restrict (φ '' A) =
      Measure.map φ (((surfaceMeasure N).restrict A).withDensity w) := by
  rw [Measure.restrict_map hφ hm,hi.preimage_image,restrict_withDensity hA]

theorem sf_area
    (hs : embedded_surface S) (hp : proper_in S V)
    (hc : IsCompact (closure W)) (hw : closure W ⊆ V) (hW : MeasurableSet W)
    (hφ : ContMDiff I₃ I₃ 1 φ) (hi : Function.Injective φ)
    (hd : ∀ x, Function.Bijective (mfderiv I₃ I₃ φ x))
    (hJ : Continuous (avJac φ)) (hm : MeasurableSet (φ '' (S ∩ W))) :
    Measure.map φ (((surfaceMeasure N).restrict (S ∩ W)).withDensity (sfWeight hs φ)) =
      (surfaceMeasure N).restrict (φ '' (S ∩ W)) := by
  have hCt : ContinuousOn (sfWeight hs φ) S :=
    ENNReal.continuous_ofReal.comp_continuousOn (hJ.comp_continuousOn (sf_gauss_continuous hs))
  obtain ⟨I,f,k,hI,hf⟩ := sf_cover hs hp hc hw
  let T := fun i => f i '' k i
  let ν := Measure.map φ ((surfaceMeasure N).withDensity (sfWeight hs φ))
  have he : ν.restrict (⋃ i ∈ I, φ '' T i) =
      (surfaceMeasure N).restrict (⋃ i ∈ I, φ '' T i) := by
    apply (Measure.restrict_biUnion_congr (t := fun i => φ '' T i) I.countable_toSet).mpr
    intro i _
    obtain ⟨_,hk,hi',hf',hd',hsub⟩ := hf i
    have hc' : IsCompact (T i) := hk.image_of_continuousOn
      (fun a ha => (hf' a ha).continuousAt.continuousWithinAt)
    unfold ν
    rw [sf_restrict_image _ hc'.measurableSet hφ.continuous.measurable hi
      (hc'.image hφ.continuous).measurableSet]
    exact sf_area_patch hs hk hi' hf' hd' hsub hφ hi hd hCt
  have hm' : φ '' (S ∩ W) ⊆ ⋃ i ∈ I, φ '' T i := by
    simpa only [image_iUnion,T] using image_mono (f := φ) hI
  have h := congrArg (fun m : Measure N => m.restrict (φ '' (S ∩ W))) he
  rw [← sf_restrict_image _ ((sf_measurable hs).inter hW) hφ.continuous.measurable hi hm]
  simpa only [Measure.restrict_restrict_of_subset hm'] using h

end RemovableSingularityLean.LocalGeometry
