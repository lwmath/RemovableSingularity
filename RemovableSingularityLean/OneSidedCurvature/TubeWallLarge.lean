/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallSurvive
import RemovableSingularityLean.OneSidedCurvature.TubeWallRankSum
import RemovableSingularityLean.OneSidedCurvature.TubeWallRankArea
import RemovableSingularityLean.OneSidedCurvature.TubeWallRankCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted mass of surviving points with large capped radius

§4. Choose a point within a factor two of the infimum
of the shifted height in each nonempty rank. Its boundary patch
pays for the rank. Sum over the disjoint compact patches.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_wall_large {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) (1 / 4)) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ {S T K : Set E3} {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
      {h : E3 → ℝ} {D D₀ : Set Plane} {d ρ M J W τ p : ℝ},
    let P := i.toContinuousLinearMap.adjoint
    let H := fun x => h x + τ
    ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
    0 < ρ → 1 ≤ M → M < J → 1 ≤ W → 2 * W * ρ ^ 4 < ρ ^ 2 / J →
    0 < τ → 0 < p → (∀ x ∈ S, 0 < h x) → D₀ ⊆ D →
    (∀ x ∈ T, x ∈ S ∧ P x ∈ ball 0 1 ∧ P x ∈ D₀ ∧ 4 * ρ < cappedRadius S d x ∧ h x ≤ ρ ^ 4) →
    (∀ k : ℕ, (∃ x ∈ T, tubeRank S e P x = (k : ENat) + 1) →
      ¬ D₀ ⊆ tubeWallDomain S e P h d (2 * ρ) (ρ ^ 2) D k) →
    (∀ y ∈ S, P y ∈ cthickening ρ D → h y ≤ M * ρ ^ 2 → y ∈ K) →
    (∀ y ∈ S, P y ∈ D → ρ ≤ cappedRadius S d y → h y ≤ ρ ^ 2 →
      tubeWallPatch S e P h d (ρ * b) M y) →
    (∀ (k : ℕ) (x : Plane),
        let A := tubeWallDomain S e P h d (2 * ρ) (ρ ^ 2) D k
        let A' := tubeWallDomain S e P h d (4 * ρ) (ρ ^ 2 / J) D k
        let u := tubeWallLift S e P k
        ¬ D₀ ⊆ A → x ∈ A' ∩ D₀ →
        ∀ a : ℝ, W * h (u x) < a →
        ∃ y ∈ frontier A' ∩ D, h (u y) < a ∧ u y ∈ S ∧ P (u y) = y ∧
          tubeRank S e P (u y) = (k : ENat) + 1 ∧ 4 * ρ ≤ cappedRadius S d (u y) ∧
          h (u y) ≤ ρ ^ 2 / J ∧ (cappedRadius S d (u y) = 4 * ρ ∨ h (u y) = ρ ^ 2 / J)) →
    (∫⁻ x in T, E (H x ^ (-p)) ∂μ) ≤ E (a * (4 * M * W) ^ p / (c * ρ ^ 2)) *
      ∫⁻ x in {x ∈ S ∩ K | cappedRadius S d x < 6 * ρ}, E (H x ^ (-p)) ∂μ := by
  obtain ⟨a,ha,harea⟩ := tube_wall_rank_area
  obtain ⟨c,hc,hdisk⟩ := tube_wall_disk_cost hb.1
  refine ⟨a,c,ha,hc,?_⟩
  intro S T K e i h D D₀ d ρ M J W τ p P H he hi hρ hM hJ hW hsmall hτ hp hpos hD hT hnot
    hcover hpatch hhit
  have hM' := zero_lt_one.trans_le hM
  have hW' := zero_lt_one.trans_le hW
  have hr := mul_pos hρ hb.1
  have hlow : ρ ^ 4 ≤ ρ ^ 2 := by
    refine (le_mul_of_one_le_left (by positivity) (show 1 ≤ 2 * W by linarith)).trans ?_
    exact hsmall.le.trans (div_le_self (sq_nonneg _) (hM.trans hJ.le))
  have hpt (x) (hx : x ∈ T) : tubeWallPatch S e P h d (ρ * b) M x := by
    obtain ⟨hxS,_,hxD,hrx,hh⟩ := hT x hx
    exact hpatch x hxS (hD hxD) (by linarith) (hh.trans hlow)
  refine tube_wall_rank_sum (fun x hx => (hT x hx).1) (fun x hx => (hpt x hx).1) ?_
  intro k A hA
  have hu : μ A ≤ E a := harea (k := k) he hi hr (fun x hx =>
    ⟨(hT x hx.1).1,(hT x hx.1).2.1,hx.2,hpt x hx.1⟩)
  let m := sInf (H '' A)
  have hlo (y) (hy : y ∈ A) : τ ≤ H y := le_add_of_nonneg_left (hpos y (hT y hy.1).1).le
  have hbound : τ ∈ lowerBounds (H '' A) := by
    rintro _ ⟨y,hy,rfl⟩
    exact hlo y hy
  have hm : 0 < m := hτ.trans_le (le_csInf (hA.image H) hbound)
  obtain ⟨_,⟨x,hx,rfl⟩,hxm⟩ := exists_lt_of_csInf_lt (hA.image H) (show m < 2 * m by linarith)
  obtain ⟨hxS,_,hxD,hxr,hxh⟩ := hT x hx.1
  have hnot' := hnot k ⟨x,hx.1,hx.2⟩
  obtain ⟨B,hB,hsub,hball,hB'⟩ := tube_wall_survive he hi hρ hb hM hJ hW hsmall hcover
    hpatch (fun z hz => hhit k z hnot' hz) hxS (hD hxD) hxD hx.2 hxr (hpos x hxS) hxh
  have hd := hdisk hρ (white_projection_lipschitz i) hB hball
  refine ⟨B,hB.measurableSet,hsub,fun y hy => (hB' y hy).1,
    tube_wall_rank_cost hp ha hc hm hρ (by positivity) hu hd hB.measurableSet
      (fun y hy => csInf_le ⟨τ,hbound⟩ (mem_image_of_mem H hy)) ?_⟩
  intro y hy
  refine ⟨hτ.trans_le (le_add_of_nonneg_left (hpos y (hsub hy).1.1).le),?_⟩
  have hmul : 1 ≤ M * (2 * W) := one_le_mul_of_one_le_of_one_le hM (by linarith)
  calc
    H y ≤ M * (2 * W * h x) + M * (2 * W) * τ := add_le_add (hB' y hy).2
      (le_mul_of_one_le_left hτ.le hmul)
    _ = M * (2 * W) * H x := by unfold H; ring
    _ ≤ M * (2 * W) * (2 * m) := mul_le_mul_of_nonneg_left hxm.le (by positivity)
    _ = _ := by ring


end RemovableSingularityLean.OneSidedCurvature
