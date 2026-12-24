/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthHardSmooth
import RemovableSingularityLean.OneSidedCurvature.HigherWindowShape
import RemovableSingularityLean.OneSidedCurvature.TubeSlabRestrict
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Localizing the position-field estimate

§3. Restriction to an open window preserves the surface
gradient of a test. Apply the smooth estimate to the restricted patch.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

local notation "B" => ball (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)} : Set E3)

open OneSidedCurvature

theorem growth_hard_window {F : E3 → E3 → ℝ} {S U : Set E3} {l L : ℝ}
    (hl : 0 < l) (hL : 0 < L)
    (hb : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n ∧ F x n ≤ L)
    (hh : ∀ x ∈ B, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hf : ∀ x ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (x,z))
    (hD : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fun y => F y n) x‖ ≤ L ∧ ‖fderiv ℝ (F x) n‖ ≤ L)
    (hs : embedded_surface S) (hp : proper_in S P₀) (hstat : stationary F S P₀)
    (ho : IsOpen U) (hu : U ⊆ P₀) (hr : U ⊆ closedBall (0:E3) (l / L)) :
    (∀ x ∈ S ∩ U, ∀ u : E3 → ℝ, gapBaseGradient (S ∩ U) u x = gapBaseGradient S u x) ∧
    ∀ v : E3 → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ x in S ∩ U, v x ^ 2 ∂μ) ≤
        16 * L ^ 2 / l ^ 2 * (∫ x in S ∩ U, ‖x‖ ^ 2 * ‖gapBaseGradient (S ∩ U) v x‖ ^ 2 ∂μ) := by
  have hp' : proper_in (S ∩ U) U := by
    refine ⟨inter_subset_right,fun x hx => ⟨?_,hx.2⟩⟩
    exact hp.2 ⟨closure_mono inter_subset_left hx.1,hu hx.2⟩
  have hstat' : stationary F (S ∩ U) U :=
    tube_slab_restrict_test hp' ho hu inter_subset_right rfl hstat
  refine ⟨?_,growth_hard_smooth hl hL hb hh hf hD (hs.inter_open ho) hp'
    hstat' ho (hu.trans sdiff_subset) hr⟩
  intro x hx u
  obtain ⟨ν,_,_,hn⟩ := exists_measurable_unit_normal hs
  have hn' : euclideanUnitNormal (S ∩ U) x (ν x) := by
    obtain ⟨hν,f,hf',hker⟩ := hn x hx.1
    refine ⟨hν,f,hf'.congr ?_,hker⟩
    filter_upwards [ho.mem_nhds hx.2] with z hz
    exact ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩
  rw [higher_window_gradient hs ho hx (hn x hx.1),
    higher_window_gradient (hs.inter_open ho) isOpen_univ ⟨hx,mem_univ _⟩ hn',inter_univ]

end RemovableSingularityLean.RemovalCriteria
