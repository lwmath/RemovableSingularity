/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBorel
import RemovableSingularityLean.LocalGeometry.TSTransitionBase
import RemovableSingularityLean.LocalGeometry.TangentNormal

/-!
# Passing from local unit normals to the surface count

§6. The pointwise choice of normal is arbitrary.
Use continuous normals on countably many open sets and equality
of the two updates at every center.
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


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

theorem band_local_borel {S R : Set E3} {Φ : E3 → ℝ} {F : E3 × E3 → ℝ}
    (hs : embedded_surface S) (hr : R ⊆ S) (hm : MeasurableSet R) (hf : Measurable F)
    (he : ∀ x ∈ R, ∀ n : E3, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      F (x,n) = Φ x) : Measurable (R.indicator Φ) := by
  have hloc (x) (hx : x ∈ R) : ∃ V ∈ 𝓝[R] x, IsOpen V ∧
      ∃ f : E3 → E3, ContinuousOn f V ∧ ∀ z ∈ R ∩ V, F (z,f z) = Φ z := by
    obtain ⟨f,V,hV,ho,hc,_,hn⟩ := exists_gap_local_normal hs (hr hx)
    refine ⟨V,mem_nhdsWithin_of_mem_nhds hV,ho,gapLocalNormal f,hc.continuousOn,?_⟩
    intro z hz
    obtain ⟨g,hg,hg'⟩ := exists_tangent_equation hs (hr hz.1)
    have hfg := ts_flip_normal (hr hz.1) (hn z ⟨hr hz.1,hz.2⟩).1 hg
    apply he z hz.1
    rw [hg',hfg]
    split <;> simp
  choose! V hv ho f hc heq using hloc
  obtain ⟨u,hus,huc,hu⟩ := TopologicalSpace.countable_cover_nhdsWithin hv
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · intro A hA
    have hh : (R.domRestrict (R.indicator Φ)) ⁻¹' A =
        ((↑) : R → E3) ⁻¹' (⋃ y ∈ u, R ∩ ((↑) : V y → E3) ''
          {z : V y | F (z,f y z) ∈ A}) := by
      ext z
      rw [mem_preimage,mem_preimage,mem_iUnion₂]
      change R.indicator Φ z ∈ A ↔ _
      rw [indicator_of_mem z.property]
      constructor
      · intro hz
        obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hu z.property)
        exact ⟨y,hy,z.property,⟨z,hy'⟩,by
          change F (z,f y z) ∈ A
          rwa [heq y (hus hy) z ⟨z.property,hy'⟩],rfl⟩
      rintro ⟨y,hy,_,w,hw,hw'⟩
      rw [← heq y (hus hy) z ⟨z.property,hw' ▸ w.property⟩,← hw']
      exact hw
    rw [hh]
    refine measurable_subtype_coe (MeasurableSet.biUnion huc ?_)
    intro y hy
    have hg : Measurable (fun z : V y => f y z) :=
      (continuousOn_iff_continuous_domRestrict.mp (hc y (hus hy))).measurable
    exact hm.inter ((ho y (hus hy)).measurableSet.subtype_image
      ((hf.comp (measurable_subtype_coe.prodMk hg)) hA))
  · have hh : Rᶜ.domRestrict (R.indicator Φ) = fun _ => (0:ℝ) := by
      ext z
      exact indicator_of_notMem z.property _
    rw [hh]
    exact measurable_const

end RemovableSingularityLean.Weights
