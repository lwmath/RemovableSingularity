/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWeakDiv
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.Foundations.Extension
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Compactly supported tests of the height flux on the full surface

§4. Localize the variation inside a relatively compact
open set containing the support of the scalar test. Both the test and
its differential vanish outside this set, so the resulting identity
holds on the whole surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry FiniteGenus RemovalCriteria
open scoped ENNReal RealInnerProductSpace ContDiff Manifold

local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

variable {F : E3 → E3 → ℝ} {S U : Set E3} {l : ℝ}

/-- Integrability on a proper surface only requires a bound and finite
area on the part of the surface meeting the compact support. -/
theorem tube_low_integrable {v : E3 → ℝ} (hs : embedded_surface S) (ho : IsOpen U)
    (hu : S ⊆ U) (hfin : ∀ K ⊆ S, IsCompact K → μ K < ⊤)
    (hp : proper_in S U) (hv : ContinuousOn v S) (hk : HasCompactSupport v)
    (ht : tsupport v ⊆ U) : IntegrableOn v S μ := by
  have hc := hp.isCompact_inter hk.isCompact ht
  have harea := hfin _ inter_subset_left hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hv.mono inter_subset_left)
  have hi : IntegrableOn v (S ∩ tsupport v) μ := by
    refine Integrable.mono' (integrableOn_const (C := C) harea.ne)
      ((hv.mono inter_subset_left).aestronglyMeasurable hc.measurableSet) ?_
    exact (ae_restrict_mem hc.measurableSet).mono hC
  rw [← inter_eq_self_of_subset_left hu]
  refine hi.of_forall_sdiff_eq_zero ((measurableSet_gap_surface hs).inter ho.measurableSet) ?_
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx.2 ⟨hx.1.1,h⟩)

/-- The weak divergence identity for a compact scalar test, with both
integrability and vanishing on the full surface. -/
theorem tube_low_weak (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (y,z))
    {h φ : E3 → ℝ} {ν : E3 → E3}
    (hs : embedded_surface S) (hstat : stationary F S U) (hu : U ⊆ B)
    (hν : Measurable ν) (hn : ∀ y ∈ S, euclideanUnitNormal S y (ν y))
    (ho : IsOpen U) (hY : ∀ y ∈ U, ContDiffAt ℝ 1 (tubeDirection F h) y)
    (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (ht : tsupport φ ⊆ U) :
    IntegrableOn (fun y => φ y * firstVariationDensity F (tubeDirection F h) y (ν y) +
      fderiv ℝ φ y (tubeFlux (F y) ‖gradient h y‖ (leafNormal h y) (ν y))) S μ ∧
    (∫ y in S, φ y * firstVariationDensity F (tubeDirection F h) y (ν y) +
      fderiv ℝ φ y (tubeFlux (F y) ‖gradient h y‖ (leafNormal h y) (ν y)) ∂μ) = 0 := by
  obtain ⟨V,hV,hφ,hVU,hkV⟩ := exists_open_between_and_isCompact_closure hk.isCompact ho ht
  obtain ⟨hi,he⟩ := tube_weak_div hl hb hh hf hs hstat hu hν hn hV hkV hVU
    (fun y hy => hY y (hVU (subset_closure hy))) hc hφ
  have hm := measurableSet_gap_surface hs
  have hz (y) (hy : y ∈ S \ (S ∩ V)) :
      φ y * firstVariationDensity F (tubeDirection F h) y (ν y) +
        fderiv ℝ φ y (tubeFlux (F y) ‖gradient h y‖ (leafNormal h y) (ν y)) = 0 := by
    have hnot : y ∉ tsupport φ := fun h => hy.2 ⟨hy.1,hφ h⟩
    rw [image_eq_zero_of_notMem_tsupport hnot, fderiv_of_notMem_tsupport ℝ hnot,
      zero_apply, zero_mul, zero_add]
  exact ⟨hi.of_forall_sdiff_eq_zero hm hz,
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm inter_subset_left hz).trans he⟩

end RemovableSingularityLean.OneSidedCurvature
