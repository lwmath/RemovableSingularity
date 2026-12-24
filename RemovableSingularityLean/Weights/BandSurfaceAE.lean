/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.NormalCharts
public import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Local almost everywhere differentiability on the surface

Apply Rademacher to the pullback on a planar disk. The affine inverse
transfers the differential back to the surface, and the area formula
transports the exceptional set with respect to surface measure.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric MeasureTheory OneSidedCurvature FiniteGenus
open scoped Topology NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem band_surface_ae {S : Set E3} (hs : embedded_surface S) {x : E3} (hx : x ∈ S)
    {f : E3 → ℝ} {K : ℝ≥0} {V : Set E3} (hv : V ∈ 𝓝 x) (hl : LipschitzOnWith K f V) :
    ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧ ∀ᵐ y ∂(surfaceMeasure E3).restrict (S ∩ U),
      DifferentiableWithinAt ℝ f S y := by
  obtain ⟨_, φ, _, h0, hc, hm, ⟨Q, hq, hi⟩, _⟩ := exists_normal_chart hs hx
  obtain ⟨L, A, hA, hL⟩ := (hc.of_le (m := 1) (by decide)).exists_lipschitzOnWith
  let G := fun y => Q (y - x)
  have hg : Continuous G := Q.continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨W, hW, ho, hxW⟩ := _root_.mem_nhds_iff.mp hi
  have ha : ∀ᶠ u in 𝓝 (0 : Plane),
      u ∈ A ∧ φ u ∈ S ∧ Q (φ u - x) = u ∧ ContDiffAt ℝ 2 φ u ∧ φ u ∈ W ∧ φ u ∈ V := by
    have H := hc.continuousAt
    rw [ContinuousAt, h0] at H
    filter_upwards [hA, hm, hq, hc.eventually (by simp), H (ho.mem_nhds hxW), H hv]
      with u hu hu' he hc' hw hv'
    exact ⟨hu, hu', he, hc', hw, hv'⟩
  obtain ⟨s, hs', hb⟩ := Metric.mem_nhds_iff.mp ha
  let D := ball (0 : Plane) s
  let U := W ∩ G ⁻¹' D
  have hU : IsOpen U := ho.inter (isOpen_ball.preimage hg)
  have he (y) (hy : y ∈ S ∩ U) : φ (G y) = y := hW hy.2.1 hy.1
  have hsub : S ∩ U ⊆ φ '' D := fun y hy => ⟨G y, hy.2.2, he y hy⟩
  have hφ : LipschitzOnWith L φ D := hL.mono (fun _ hu => (hb hu).1)
  have hF : LipschitzOnWith (K * L) (f ∘ φ) D :=
    hl.comp hφ (fun _ hu => (hb hu).2.2.2.2.2)
  have hxU : x ∈ U := by
    refine ⟨hxW, ?_⟩
    change Q (x - x) ∈ D
    rw [sub_self, map_zero]
    exact mem_ball_self hs'
  refine ⟨U, hU, hxU, ?_⟩
  apply ae_restrict_of_ae_restrict_of_subset hsub
  apply (higher_ae_image_iff (fun _ hu => (hb hu).2.2.2.1)
    (fun _ hu => (hb hu).2.2.1) _).mpr
  filter_upwards [ae_restrict_mem measurableSet_ball,
    hF.ae_differentiableWithinAt (μ := volume) measurableSet_ball] with u hu hd
  have hq' : G (φ u) = u := (hb hu).2.2.1
  have hy : φ u ∈ S ∩ U := ⟨(hb hu).2.1, (hb hu).2.2.2.2.1, by
    rw [mem_preimage, hq']
    exact hu⟩
  have hf : DifferentiableAt ℝ (f ∘ φ) (G (φ u)) := by
    rw [hq']
    exact hd.differentiableAt (isOpen_ball.mem_nhds hu)
  have hG : DifferentiableAt ℝ G (φ u) :=
    Q.differentiableAt.comp _ (differentiableAt_id.sub_const _)
  refine (hf.comp (φ u) hG).differentiableWithinAt.congr_of_eventuallyEq_of_mem ?_ hy.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy.2)]
    with y hys hyu
  exact congrArg f (he y ⟨hys, hyu⟩).symm

end RemovableSingularityLean.Weights
