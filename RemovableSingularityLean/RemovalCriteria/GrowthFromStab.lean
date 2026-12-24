/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthWulff
public import RemovableSingularityLean.RemovalCriteria.GrowthLocalStab
public import RemovableSingularityLean.RemovalCriteria.GrowthInWindow
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# The low growth alternative from the scalar stability inequality

§3. Shrink the punctured neighborhood inside
a radius supplied by the Wulff estimate. This gives the area bound
and the stability inequality on the same window.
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

local notation "K" => closedBall (0 : E3) 1

theorem growth_from_stab {C : ℝ} (hC : 0 < C) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧
    ∀ {F : E3 → E3 → ℝ} {S : Set E3} {l : ℝ}, 0 < l →
    (∀ y ∈ K, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
    (∀ y ∈ K, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
    (∀ y ∈ K, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
    (∀ y ∈ K, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
    embedded_surface S → proper_in S P₀ → stationary F S P₀ →
    ∀ {W : Set E3} {R : ℝ}, IsOpen W → 0 < R → ball (0 : E3) R \ {0} ⊆ W →
    (∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ x in S ∩ W, gapBaseCurvature S x ^ 2 * φ x ^ 2 ∂μ) ≤
        C * (∫ x in S ∩ W, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ)) →
    let a := growthArea S
    IsBoundedUnder (· ≤ ·) atTop (dyadicRate a) ∧
    liminf (dyadicRate a) atTop ≤ limsup (dyadicRate a) atTop ∧
    limsup (dyadicRate a) atTop < 1 ∧
    ((limsup (dyadicRate a) atTop = 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ IntegrableOn (fun x => gapBaseCurvature S x ^ 2)
        (S ∩ ball (0 : E3) ρ) μ) ∨ s₀ < liminf (dyadicRate a) atTop) := by
  obtain ⟨s₀,hs₀,hs₁,h⟩ := growth_in_window hC
  refine ⟨s₀,hs₀,hs₁,?_⟩
  intro F S l hl hf hh hb hell hS hp hstat W R ho hR hw hstab
  obtain ⟨σ,A,hσ,hσ₂,harea⟩ := growth_wulff hl hf hh hb hell hS hp hstat
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < min R 1 :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hR zero_lt_one)))
  obtain ⟨r,⟨hfin,_⟩,hr,hr'⟩ := (harea.and hsmall).exists
  let V := ball (0:E3) r \ {0}
  have hv : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have hsub : V ⊆ W :=
    (sdiff_subset_sdiff_left (ball_subset_ball (lt_min_iff.mp hr').1.le)).trans hw
  have hP : V ⊆ P₀ := sdiff_subset_sdiff_left (ball_subset_ball (lt_min_iff.mp hr').2.le)
  have hμ : μ (S ∩ V) < ⊤ := by
    change ((surfaceMeasure E3).restrict S) V < ⊤ at hfin
    rwa [Measure.restrict_apply hv.measurableSet,inter_comm] at hfin
  have hub := (growth_power hσ₂ harea).1
  have hlb : IsBoundedUnder (· ≥ ·) atTop (dyadicRate (growthArea S)) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall (dyadic_rate_nonneg (growth_area_nonneg S)))⟩
  refine ⟨hub,liminf_le_limsup hub hlb,?_⟩
  exact h hl (fun y hy => hb y (ball_subset_closedBall hy))
    (fun y hy => hh y (ball_subset_closedBall hy))
    (fun y hy => hf y (ball_subset_closedBall hy)) hS hp hstat hv hP hμ
    (growth_local_stab hS ho hsub hstab) hσ hσ₂ harea hr (Subset.refl V)

end RemovableSingularityLean.RemovalCriteria
