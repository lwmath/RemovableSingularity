/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFBase
public import RemovableSingularityLean.LocalGeometry.SFCover
public import RemovableSingularityLean.LocalGeometry.SFPatchTangent
public import RemovableSingularityLean.LocalGeometry.AVAreaWindow

/-!
# Mass and energy of a surface varifold

§2. The Gauss map is continuous on the surface. Its
pushforward has precisely unit multiplicity and recovers the original
integrand for every measurable localization.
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

omit [MeasurableSpace N] [BorelSpace N] in
theorem sf_gauss_continuous (hs : embedded_surface S) : ContinuousOn (sfGauss hs) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (sf_tangent_continuous hs).congr fun x => (sf_gauss hs x.property).symm

theorem sf_gauss_measurable (hs : embedded_surface S) :
    AEMeasurable (sfGauss hs) ((surfaceMeasure N).restrict S) :=
  (sf_gauss_continuous hs).aemeasurable (sf_measurable hs)

theorem sf_restrict (hs : embedded_surface S) (hW : MeasurableSet W) :
    (sfSurface hs).restrict {P : AVPlane N | P.base ∈ W} =
      Measure.map (sfGauss hs) ((surfaceMeasure N).restrict (S ∩ W)) := by
  rw [sfSurface,Measure.restrict_map_of_aemeasurable (sf_gauss_measurable hs)
    (show MeasurableSet {P : AVPlane N | P.base ∈ W} from av_base_continuous.measurable hW)]
  change Measure.map (sfGauss hs) (((surfaceMeasure N).restrict S).restrict W) = _
  rw [Measure.restrict_restrict hW,inter_comm W S]

theorem sf_mass (hs : embedded_surface S) (hW : MeasurableSet W) :
    sfSurface hs {P : AVPlane N | P.base ∈ W} = surfaceMeasure N (S ∩ W) := by
  rw [sfSurface,Measure.map_apply_of_aemeasurable (sf_gauss_measurable hs)
    (show MeasurableSet {P : AVPlane N | P.base ∈ W} from av_base_continuous.measurable hW)]
  change (surfaceMeasure N).restrict S W = _
  rw [Measure.restrict_apply hW,inter_comm]

theorem sf_integral (hs : embedded_surface S) (hW : MeasurableSet W)
    {g : AVPlane N → ℝ} (hg : Measurable g) :
    (∫ P in {P : AVPlane N | P.base ∈ W}, g P ∂sfSurface hs) =
      ∫ x in S ∩ W, g (sfGauss hs x) ∂surfaceMeasure N := by
  rw [sf_restrict hs hW,integral_map
    ((sf_gauss_continuous hs).mono inter_subset_left |>.aemeasurable
      ((sf_measurable hs).inter hW)) hg.aestronglyMeasurable]

theorem sf_energy_iff (hG : elliptic_integrand G) (he : extends_plane_integrand G F)
    (hs : embedded_surface S) (hW : MeasurableSet W) {a : ℝ} :
    has_energy G S W a ↔
      IntegrableOn (fun P : AVPlane N => F P.base P.plane)
        {P | P.base ∈ W} (sfSurface hs) ∧
      a = ∫ P in {P : AVPlane N | P.base ∈ W}, F P.base P.plane ∂sfSurface hs := by
  let g := fun P : AVPlane N => F P.base P.plane
  have hg := av_plane_continuous hG he
  have hm := (sf_measurable hs).inter hW
  have hc : AEMeasurable (sfGauss hs) ((surfaceMeasure N).restrict (S ∩ W)) :=
    ((sf_gauss_continuous hs).mono inter_subset_left).aemeasurable hm
  have hd (x) (hx : x ∈ S ∩ W) : surface_density G S x (g (sfGauss hs x)) := by
    rw [sf_gauss hs hx.1]
    have hu := (hs x hx.1).choose_spec
    have hu' : defines_surface_at 1 (hs x hx.1).choose S x :=
      ⟨hu.1.of_le (by norm_cast),hu.2⟩
    exact (he.surface_density_iff hx.1 hu').mpr rfl
  rw [sf_integral hs hW hg.measurable,IntegrableOn,sf_restrict hs hW,
    integrable_map_measure hg.aestronglyMeasurable hc]
  constructor
  · rintro ⟨_,d,hi,hh,rfl⟩
    have ha : d =ᵐ[(surfaceMeasure N).restrict (S ∩ W)] g ∘ sfGauss hs :=
      (ae_restrict_iff' hm).mpr (Eventually.of_forall fun x hx =>
        (hh x hx).unique (hd x hx) hG)
    exact ⟨hi.congr ha,integral_congr_ae ha⟩
  · rintro ⟨hi,ha⟩
    exact ⟨hm,g ∘ sfGauss hs,hi,hd,ha⟩

end RemovableSingularityLean.LocalGeometry
