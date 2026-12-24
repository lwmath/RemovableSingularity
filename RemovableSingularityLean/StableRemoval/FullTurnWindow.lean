/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnCell
public import RemovableSingularityLean.OneSidedCurvature.MassStationaryPartition
import RemovableSingularityLean.OneSidedCurvature.MassGaussBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The quadratic polar estimate on a compact window

§7. The stationary partition supplies the disjoint
cells and the two curvature bounds on each core. The radius
threshold and comparison constant are independent of the test
and of the parameter used to control its first derivative.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

theorem full_turn_window {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ B τ : ℝ, 0 < B ∧ 0 < τ ∧ ∀ {S V K : Set E3} {d t ε : ℝ} {w : E3 → ℝ},
      embedded_surface S → proper_in S P₀ → stationary F S P₀ →
      IsCompact K → K ⊆ P₀ ∩ ball (0 : E3) (1/4) →
      (∀ x ∈ S ∩ V, closedBall x (3*t) ⊆ K) → 0 < t → t ≤ d → t ≤ τ → 0 < ε →
      ContDiff ℝ 1 w →
      (∫⁻ y in {x ∈ S ∩ V | cappedRadius S d x < t}, E (w y ^ 2) ∂μ) ≤
        E (B*t^2) * ∫⁻ y in S ∩ K, E (fullTurnAreaCost S ε w y) ∂μ := by
  obtain ⟨c,hc,_,hpart⟩ := mass_stationary_partition hl hb hh hf hell
  obtain ⟨H,hH,hga⟩ := mass_gauss_bound hl hb hh hf hell
  obtain ⟨B,hB,hest⟩ := full_turn_flow_bound (c := min c (1 / 8192))
    (lt_min hc (by norm_num)) (min_le_right _ _)
  have he : ∀ᶠ t : ℝ in 𝓝 0, t < 1 / 8 ∧ H * (2 * t) ^ 2 < 1 / 8 := by
    have hh' : Continuous (fun t : ℝ => H * (2 * t) ^ 2) := by fun_prop
    refine Filter.Eventually.and (p := fun t => t < 1 / 8)
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)) ?_
    exact hh'.continuousAt.eventually (gt_mem_nhds (by norm_num : H * (2 * (0 : ℝ)) ^ 2 < 1 / 8))
  obtain ⟨τ,hτ,hsmall⟩ := nhds_basis_closedBall.mem_iff.mp he
  refine ⟨B,τ,hB,hτ,?_⟩
  intro S V K d t ε w hS hp hstat hk hku hwin ht htd htτ hε hw
  obtain ⟨ht',hshort⟩ := hsmall (mem_closedBall_zero_iff.mpr
    (show ‖t‖ ≤ τ by rwa [Real.norm_of_nonneg ht.le]))
  have ho : IsOpen P₀ := isOpen_ball.sdiff isClosed_singleton
  have hpatch := massStationary.of_punctured hstat
  obtain ⟨C,rank,hC,hCK,_,_,_,_,hcell,hcore,hsum⟩ :=
    hpart hS hpatch hp ho hk hku hwin ht htd ht'
  apply hsum
  intro z hz
  obtain ⟨hm,_,hq,hmax⟩ := hcell z hz
  have hq₀ : 0 < gapBaseCurvature S z := lt_trans (by positivity) hq
  refine hest hS hp hε hk (hku.trans inter_subset_left) hC hz (hCK hz).1
    (fun z hz => (hcell z hz).2.1) ht ht' hH hshort.le ?_ hm hq hmax ?_
    (fun _ _ => hw.contDiffAt.contDiffWithinAt)
  · intro y hy
    exact hga hS hpatch y hy.1
      (ball_subset_closedBall (ball_subset_ball (by norm_num) (hku hy.2).2))
  · intro y hy hd
    exact ((hcore z hz).2 y hy (hd.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (min_le_left _ _) hq₀.le)))).2.1

end RemovableSingularityLean.StableRemoval
