/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRecenter
public import RemovableSingularityLean.Weights.BandEndpointAE
public import RemovableSingularityLean.Weights.BandDomain
public import RemovableSingularityLean.Weights.BandStep
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum

/-!
# Regular frames on a set of full area in every counting band
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_regular_frames (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ᵐ z ∂(surfaceMeasure E3).restrict (countDomain S M δ (i+1)),
        ∃ p n s a, bandFrame S M δ i z p n s a ∧
          ∀ y ∈ s, y ≠ 0 → bandLabelRegular s a (bandLength (δ (i+1)*M)) y z := by
  filter_upwards [band_frame hs hp h hd hstep N,band_domains hs hp h hd hstep N] with M hf hdom
  intro i hi
  let R := countDomain S M δ (i+1)
  have hR : MeasurableSet R := count_domain_measurable hs hp M δ _
  have aux (x : R) : ∃ U : Set E3, IsOpen U ∧ x.val ∈ U ∧
      ∀ᵐ z ∂(surfaceMeasure E3).restrict (R ∩ U),
        ∃ p n s a, bandFrame S M δ i z p n s a ∧
          ∀ y ∈ s, y ≠ 0 → bandLabelRegular s a (bandLength (δ (i+1)*M)) y z := by
    obtain ⟨p,n,s,a,hh⟩ := hf i hi x x.property
    obtain ⟨U,hu,hx,he⟩ := band_endpoint_ae hs x.property.1.1 hh (bandLength (δ (i+1)*M))
    obtain ⟨V,hv,hv'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (band_patch hh)
    obtain ⟨W,hw,ho,hx'⟩ := _root_.mem_nhds_iff.mp hv
    refine ⟨U ∩ W,hu.inter ho,⟨hx,hx'⟩,?_⟩
    have hsub : R ∩ (U ∩ W) ⊆ S ∩ U := fun _ hz => ⟨hz.1.1.1,hz.2.1⟩
    filter_upwards [ae_restrict_mem (hR.inter (hu.inter ho).measurableSet),
      ae_restrict_of_ae_restrict_of_subset hsub he] with z hz hd
    exact band_recenter hs hz.1 (hv' ⟨hw hz.2.2,hz.1.1.1⟩) hd
      (fun n hn t ht => ((hdom i hi z hz.1 n hn).2.2 t ht).1)
  choose U ho hx hu using aux
  exact ae_restrict_of_open_cover ho (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hx ⟨z,hz⟩⟩) hu

end RemovableSingularityLean.Weights
