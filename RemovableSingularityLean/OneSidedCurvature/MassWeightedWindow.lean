/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowBound
public import RemovableSingularityLean.OneSidedCurvature.MassGaussBound
public import RemovableSingularityLean.OneSidedCurvature.MassStationaryPartition
import RemovableSingularityLean.OneSidedCurvature.TubeRayGauss
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weighted small-radius tail on a compact window

§4. Choose the curvature scale and the comparison time
before the integrand and surface. The weighted estimate then uses the
actual cells and their geodesics, with no free polar data.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

open MeasureTheory

local notation "B" => ball (0 : E3) 1
local notation "O" => ball (0 : E3) (1 / 4)

theorem mass_weighted_window_uniform {l : ℝ} (hl : 0 < l) {R : ℝ} (hR : 0 < R)
    {s : ℝ} (hs : 2 < s) :
    ∃ A τ : ℝ, 0 < A ∧ 0 < τ ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
      tubeChordBounds F R →
    ∀ {S U V K : Set E3} {d t : ℝ},
      embedded_surface S → massStationary F S → proper_in S U → IsOpen U →
      IsCompact K → K ⊆ U ∩ O → (∀ x ∈ S ∩ V, closedBall x (3 * t) ⊆ K) →
      0 < t → t ≤ d → t ≤ τ → ∀ w : E3 → ℝ, (∀ y ∈ S ∩ K, ContDiffWithinAt ℝ 1 w S y) →
      (∫⁻ y in {x ∈ S ∩ V | cappedRadius S d x < t},
        ENNReal.ofReal (|w y| ^ s) ∂surfaceMeasure E3) ≤
        ENNReal.ofReal (A * t ^ s) * ∫⁻ y in S ∩ K, massEnergy S s w y ∂surfaceMeasure E3 := by
  obtain ⟨c,hc,_,hpart⟩ := mass_stationary_partition_uniform hl hR
  obtain ⟨H,hH,hga⟩ := tube_ray_gauss hl hR
  obtain ⟨A,hA,hest⟩ := mass_flow_bound s (min c (1 / 8192)) hs
    (lt_min hc (by norm_num)) (min_le_right _ _)
  have he : ∀ᶠ t : ℝ in 𝓝 0, t < 1 / 8 ∧ H * (2 * t) ^ 2 < 1 / 8 := by
    have hh' : Continuous (fun t : ℝ => H * (2 * t) ^ 2) := by fun_prop
    refine Filter.Eventually.and (p := fun t => t < 1 / 8)
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)) ?_
    exact
      (hh'.continuousAt.eventually (gt_mem_nhds (by norm_num : H * (2 * (0 : ℝ)) ^ 2 < 1 / 8)))
  obtain ⟨τ,hτ,hsmall⟩ := nhds_basis_closedBall.mem_iff.mp he
  refine ⟨A,τ,hA,hτ,?_⟩
  intro F hb hh hf hell hjet S U V K d t hS hstat hp ho hk hku hwin ht htd htτ w hw
  obtain ⟨ht',hshort⟩ := hsmall (mem_closedBall_zero_iff.mpr
    (show ‖t‖ ≤ τ by rwa [Real.norm_of_nonneg ht.le]))
  obtain ⟨C,rank,hC,hCK,_,_,_,_,hcell,hcore,hsum⟩ :=
    hpart hb hh hf hell hjet hS hstat hp ho hk hku hwin ht htd ht'
  apply hsum
  intro z hz
  obtain ⟨hm,hsub,hq,hmax⟩ := hcell z hz
  have hq₀ : 0 < gapBaseCurvature S z := lt_trans (by positivity) hq
  refine hest hS hp ho hk (hku.trans inter_subset_left) hC hz (hCK hz).1
    (fun z hz => (hcell z hz).2.1) ht ht' hH hshort.le ?_ hm hq hmax ?_
    (fun y hy => hw _ (hsub hy))
  · intro y hy
    exact hga hb hh hf hell hjet hS hstat y hy.1
      (ball_subset_closedBall (ball_subset_ball (by norm_num) (hku hy.2).2))
  · intro y hy hd
    exact ((hcore z hz).2 y hy (hd.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (min_le_left _ _) hq₀.le)))).2.1

theorem mass_weighted_window {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {s : ℝ} (hs : 2 < s) :
    ∃ A τ : ℝ, 0 < A ∧ 0 < τ ∧ ∀ {S U V K : Set E3} {d t : ℝ},
      embedded_surface S → massStationary F S → proper_in S U → IsOpen U →
      IsCompact K → K ⊆ U ∩ O → (∀ x ∈ S ∩ V, closedBall x (3 * t) ⊆ K) →
      0 < t → t ≤ d → t ≤ τ → ∀ w : E3 → ℝ, (∀ y ∈ S ∩ K, ContDiffWithinAt ℝ 1 w S y) →
      (∫⁻ y in {x ∈ S ∩ V | cappedRadius S d x < t},
        ENNReal.ofReal (|w y| ^ s) ∂surfaceMeasure E3) ≤
        ENNReal.ofReal (A * t ^ s) * ∫⁻ y in S ∩ K, massEnergy S s w y ∂surfaceMeasure E3 := by
  obtain ⟨R,hR,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨A,τ,hA,hτ,h⟩ := mass_weighted_window_uniform hl hR hs
  exact ⟨A,τ,hA,hτ,h hb hh hf hell hjet⟩

end RemovableSingularityLean.OneSidedCurvature
