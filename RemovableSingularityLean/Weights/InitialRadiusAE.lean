/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialRadiusGradient
import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic.Linarith

/-!
# Almost everywhere differentiability of the relative radius

§6. Rademacher applies on a disk avoiding the puncture.
The chart has a linear inverse up to translation. Pull its relative
differential back to the surface and transport the exceptional set
by the area formula.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature FiniteGenus
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open MeasureTheory

private theorem initial_radius_patch {S : Set E3} (hs : embedded_surface S)
    (hp : proper_in S P₀) (x : E3) (hx : x ∈ S) :
    ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧
      (∃ L, LipschitzOnWith L (relativeCurvatureRadius S) (S ∩ U)) ∧
      ∀ᵐ y ∂(surfaceMeasure E3).restrict (S ∩ U),
        DifferentiableWithinAt ℝ (relativeCurvatureRadius S) S y := by
  let d := relativeCurvatureRadius S
  obtain ⟨n,φ,hφ⟩ := exists_normal_chart hs hx
  obtain ⟨r,hr,hl⟩ := initial_lift hφ
  obtain ⟨_,h0,hc,hm,⟨Q,hq,hi⟩,_⟩ := hφ
  let G := fun y => Q (y - x)
  have hg : Continuous G := Q.continuous.comp (continuous_id.sub continuous_const)
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 hx).2
  obtain ⟨V,hV,ho,hxV⟩ := _root_.mem_nhds_iff.mp hi
  have ha : ∀ᶠ u in 𝓝 (0:Plane),
      u ∈ ball 0 r ∧ φ u ∈ S ∧ Q (φ u - x) = u ∧ ContDiffAt ℝ 2 φ u ∧
      φ u ∈ V ∧ ‖x‖/2 < ‖φ u‖ := by
    have H := hc.continuousAt
    rw [ContinuousAt,h0] at H
    exact (show ∀ᶠ u in 𝓝 (0:Plane), u ∈ ball 0 r from ball_mem_nhds _ hr).and (hm.and (hq.and ((hc.eventually (by norm_num)).and
      ((H.eventually (ho.eventually_mem hxV)).and (H.norm.eventually (lt_mem_nhds (half_lt_self hn)))))))
  obtain ⟨s,hs',hb⟩ := Metric.mem_nhds_iff.mp ha
  let D := ball (0:Plane) s
  let U := V ∩ G ⁻¹' D
  have hU : IsOpen U := ho.inter (isOpen_ball.preimage hg)
  have he (y) (hy : y ∈ S ∩ U) : φ (G y) = y := hV hy.2.1 hy.1
  have hsub : S ∩ U ⊆ φ '' D := fun y hy => ⟨G y,hy.2.2,he y hy⟩
  let K : ℝ≥0 := ⟨4 / ‖x‖,by positivity⟩
  have hL : LipschitzOnWith K (d ∘ φ) D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hu' := hb hu
    have hv' := hb hv
    rw [dist_comm,dist_eq_norm,dist_comm u v]
    refine (initial_radius_change hp hu'.2.1 hv'.2.1 (dist_nonneg : 0 ≤ dist u v)
      (hl u hu'.1 v hv'.1)).trans ?_
    rw [dist_comm v u]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    have h := hu'.2.2.2.2.2
    change 2 / ‖φ u‖ ≤ 4 / ‖x‖
    rw [div_le_div_iff₀ (by linarith only [hn,h]) hn]
    linarith only [h]
  have hxU : x ∈ U := by
    refine ⟨hxV,?_⟩
    change Q (x - x) ∈ D
    rw [sub_self,map_zero]
    exact mem_ball_self hs'
  refine ⟨U,hU,hxU,?_,?_⟩
  · have hG : LipschitzWith ‖Q‖₊ G := by
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      simpa only [dist_sub_right] using Q.lipschitzWith.dist_le_mul (y - x) (z - x)
    have H := hL.comp hG.lipschitzOnWith (s := S ∩ U) (fun _ hy => hy.2.2)
    refine ⟨K * ‖Q‖₊,?_⟩
    intro y hy z hz
    simpa only [Function.comp_apply,he y hy,he z hz,d] using H hy hz
  apply ae_restrict_of_ae_restrict_of_subset hsub
  apply (higher_ae_image_iff (fun _ hu => (hb hu).2.2.2.1)
    (fun _ hu => (hb hu).2.2.1) _).mpr
  filter_upwards [ae_restrict_mem measurableSet_ball,
    hL.ae_differentiableWithinAt (μ := volume) measurableSet_ball] with u hu hd
  have hq' : G (φ u) = u := (hb hu).2.2.1
  have hy : φ u ∈ S ∩ U := ⟨(hb hu).2.1,(hb hu).2.2.2.2.1,by
    rw [mem_preimage,hq'];exact hu⟩
  have hf : DifferentiableAt ℝ (d ∘ φ) (G (φ u)) := by
    rw [hq']
    exact hd.differentiableAt (isOpen_ball.mem_nhds hu)
  have hG : DifferentiableAt ℝ G (φ u) := Q.differentiableAt.comp _ (differentiableAt_id.sub_const _)
  refine (hf.comp (φ u) hG).differentiableWithinAt.congr_of_eventuallyEq_of_mem ?_ hy.1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy.2)] with y hys hyu
  exact congrArg d (he y ⟨hys,hyu⟩).symm

theorem initial_radius_ae {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀) :
    LocallyLipschitzOn S (relativeCurvatureRadius S) ∧
    ∀ᵐ y ∂(surfaceMeasure E3).restrict S,
      DifferentiableWithinAt ℝ (relativeCurvatureRadius S) S y := by
  choose U ho hx hl h using fun x : S => initial_radius_patch hs hp x x.property
  refine ⟨?_,ae_restrict_of_open_cover ho (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩) h⟩
  intro y hy
  obtain ⟨L,hL⟩ := hl ⟨y,hy⟩
  exact ⟨L,S ∩ U ⟨y,hy⟩,inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((ho ⟨y,hy⟩).mem_nhds (hx ⟨y,hy⟩))),hL⟩

end RemovableSingularityLean.Weights
