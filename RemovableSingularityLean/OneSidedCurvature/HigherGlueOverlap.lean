/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum

/-!
# Agreement almost everywhere on chart overlaps

§4. Pull the local coordinate balls back by the fixed
affine projection. Their preimages cover the entire intersection of
the two images. A countable subcover suffices to discard all exceptional
sets, even for an overlap with many connected components.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter LocalGeometry
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "disk" => ball (0 : Plane)
local notation "μ" => surfaceMeasure E3

/-- Transfer a local comparison in the first coordinates to the whole
overlap with respect to the given surface measure. -/
theorem higher_overlap_ae {F : E3 → E3 → ℝ} {S : Set E3} (A B : HigherFluxChart F S)
    (hloc : ∀ p ∈ disk A.r, ∀ q ∈ disk B.r, A.X p = B.X q →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ᵐ y ∂volume.restrict (ball p ρ),
        A.L (A.X y) = B.L (A.X y) ∧ A.Y (A.X y) = B.Y (A.X y)) :
    ∀ᵐ z ∂(μ).restrict ((S ∩ A.O) ∩ (S ∩ B.O)),
      A.L z = B.L z ∧ A.Y z = B.Y z := by
  let T := (S ∩ A.O) ∩ (S ∩ B.O)
  let P := fun z => A.L z = B.L z ∧ A.Y z = B.Y z
  let π := fun z => A.Q (z - A.x)
  have hc : Continuous π := A.Q.continuous.comp (continuous_id.sub continuous_const)
  have hX (y) (hy : y ∈ disk A.r) := (A.graph y (ball_subset_ball A.hrR.le hy)).1
  have hq (y) (hy : y ∈ disk A.r) := (A.graph y (ball_subset_ball A.hrR.le hy)).2.2.2.2.2.1
  have hchart (z : T) : ∃ U : Set E3, IsOpen U ∧ z.val ∈ U ∧
      ∀ᵐ w ∂(μ).restrict (T ∩ U), P w := by
    obtain ⟨p,hp,hp'⟩ := (show z.val ∈ A.X '' disk A.r by rw [← A.image]; exact z.property.1)
    obtain ⟨q,hb,hb'⟩ := (show z.val ∈ B.X '' disk B.r by rw [← B.image]; exact z.property.2)
    obtain ⟨ρ,hρ,he⟩ := hloc p hp q hb (hp'.trans hb'.symm)
    let U := π ⁻¹' ball p ρ
    have hu : IsOpen U := isOpen_ball.preimage hc
    have hz : z.val ∈ U := by
      change A.Q (z.val - A.x) ∈ ball p ρ
      rw [← hp', hq p hp]
      exact mem_ball_self hρ
    refine ⟨U,hu,hz,?_⟩
    have hsub : T ∩ U ⊆ U ∩ (A.X '' disk A.r) := by
      rw [← A.image]
      exact fun _ h => ⟨h.2,h.1.1⟩
    apply ae_restrict_of_ae_restrict_of_subset hsub
    rw [← Measure.restrict_restrict hu.measurableSet, ae_restrict_iff' hu.measurableSet]
    apply (higher_ae_image_iff hX hq _).mpr
    have he' : ∀ᵐ y ∂volume, y ∈ ball p ρ → P (A.X y) :=
      (ae_restrict_iff' measurableSet_ball).mp he
    filter_upwards [ae_restrict_mem measurableSet_ball,
      he'.filter_mono (ae_mono Measure.restrict_le_self)] with y hy hy' hyU
    change A.Q (A.X y - A.x) ∈ ball p ρ at hyU
    rw [hq y hy] at hyU
    exact hy' hyU
  choose U hu hmem he using hchart
  exact ae_restrict_of_open_cover hu
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, hmem ⟨z,hz⟩⟩) he

end RemovableSingularityLean.OneSidedCurvature
