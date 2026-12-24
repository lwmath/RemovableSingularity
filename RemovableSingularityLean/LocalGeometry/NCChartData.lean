/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartIntegrand
public import RemovableSingularityLean.Foundations.Variation
import RemovableSingularityLean.LocalGeometry.ChartBounds
import RemovableSingularityLean.LocalGeometry.ChartStationary
import RemovableSingularityLean.LocalGeometry.NCChartTangent

/-!
# Data for second variations in one chart

§2. An interior compact coordinate ball gives a positive
lower bound on the unit normals, regularity off zero and the same
stationarity condition for every smaller compactly supported field.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology
open scoped Manifold ContDiff

local notation "I₃" => 𝓘(ℝ, E3)

open Bundle Metric
open scoped Bundle

local notation "B" => ball (0 : E3) 1

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  {S V : Set N}

/-- The Euclidean hypotheses follow from the original manifold data. -/
theorem nc_chart_data (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (hs : embedded_surface S) (hp : proper_in S V)
    (hstat : stationary G S V) (hb : closedBall (0 : E3) 1 ⊆ e.target)
    (hw : e.symm '' closedBall (0 : E3) 1 ⊆ V) :
    let F := fun y z => chartIntegrand e G (y,z)
    let A := e '' (S ∩ e.source)
    let U := e '' (e.source ∩ V)
    ∃ l : ℝ, 0 < l ∧
      (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n) ∧
      (∀ y ∈ B, ∀ (v : E3) (t : ℝ), F y (t • v) = |t| * F y v) ∧
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (y,z)) ∧
      embedded_surface A ∧ proper_in A U ∧ B ⊆ U ∧ stationary (N := E3) F A B := by
  intro F A U
  have he' := contMDiffOn_of_mem_maximalAtlas he
  have hei := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨l,_,hl,_,h⟩ := chartIntegrand_bounds he' hei hG (isCompact_closedBall _ _) hb
  have hu : B ⊆ U := by
    intro y hy
    have hc := ball_subset_closedBall hy
    exact ⟨e.symm y,⟨e.map_target (hb hc),hw (mem_image_of_mem e.symm hc)⟩,e.right_inv (hb hc)⟩
  refine ⟨l,hl,fun x hx n hn => (h x (ball_subset_closedBall hx) n hn).1.1,
    fun y _ v t => chartIntegrand_smul e hG y v t,?_,
    nc_chart_embedded he hs,nc_chart_proper hp,hu,?_⟩
  · intro y hy z hz
    exact (contDiffAt_chartIntegrand he' hei hG (hb (ball_subset_closedBall hy)) hz).of_le
      (by decide)
  · intro X hX W ho hk hW hXW
    exact chart_stationary he hG hstat X hX W ho hk (hW.trans hu) hXW

end RemovableSingularityLean.LocalGeometry
