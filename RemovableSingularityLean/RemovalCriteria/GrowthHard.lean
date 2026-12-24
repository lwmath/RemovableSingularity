/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthHardLimit
public import RemovableSingularityLean.RemovalCriteria.GrowthHardWindow
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Hardy inequality in a punctured ball

§3. The radius and the constant depend only on the
bounds for the integrand. Test functions may have either sign and
need only be Lipschitz on the surface in the smaller ball.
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

theorem growth_hard {F : E3 → E3 → ℝ} {l L : ℝ}
    (hl : 0 < l) (hL : 0 < L)
    (hb : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n ∧ F x n ≤ L)
    (hh : ∀ x ∈ B, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hf : ∀ x ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (x,z))
    (hD : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fun y => F y n) x‖ ≤ L ∧ ‖fderiv ℝ (F x) n‖ ≤ L)
    {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀) (hstat : stationary F S P₀)
    {r : ℝ} (hr : r ≤ min 1 (l / L)) :
    let U := ball (0 : E3) r \ {0}
    let M := S ∩ U
    ∀ u : E3 → ℝ, (∃ b, LipschitzOnWith b u M) → HasCompactSupport (M.domRestrict u) →
      IntegrableOn (fun x => u x ^ 2) M μ ∧
      IntegrableOn (fun x => ‖x‖ ^ 2 * ‖gapBaseGradient S u x‖ ^ 2) M μ ∧
      (∫ x in M, u x ^ 2 ∂μ) ≤
        16 * L ^ 2 / l ^ 2 * (∫ x in M, ‖x‖ ^ 2 * ‖gapBaseGradient S u x‖ ^ 2 ∂μ) := by
  intro U M u hlip hcomp
  have ho : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hU : U ⊆ P₀ := sdiff_subset_sdiff_left (ball_subset_ball (le_min_iff.mp hr).1)
  have hc : U ⊆ closedBall (0:E3) (l / L) :=
    sdiff_subset.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (le_min_iff.mp hr).2))
  obtain ⟨he,h⟩ := growth_hard_window hl hL hb hh hf hD hs hp hstat ho hU hc
  obtain ⟨hi,hj,hh'⟩ := growth_hard_limit (hs.inter_open ho) ho inter_subset_right
    (hU.trans sdiff_subset) h u hlip hcomp
  have hm : MeasurableSet M := (measurableSet_gap_surface hs).inter ho.measurableSet
  have heq : EqOn (fun x => ‖x‖ ^ 2 * ‖gapBaseGradient M u x‖ ^ 2)
      (fun x => ‖x‖ ^ 2 * ‖gapBaseGradient S u x‖ ^ 2) M := by
    intro x hx
    dsimp only
    rw [he x hx u]
  refine ⟨hi,hj.congr_fun heq hm,?_⟩
  rw [← setIntegral_congr_fun hm heq]
  exact hh'

end RemovableSingularityLean.RemovalCriteria
