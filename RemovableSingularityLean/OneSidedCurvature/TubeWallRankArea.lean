/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallLift
import RemovableSingularityLean.OneSidedCurvature.TubeWallUpperArea
import RemovableSingularityLean.OneSidedCurvature.TubeSlabCount
import RemovableSingularityLean.RemovalCriteria.WhiteDilationGraph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Area comparison for a single surviving rank

§4. The selected lift has speed at most two on the
union of the rank disks. Restrict its base to the unit disk for
the upper bound. The lower bound uses the projected half disk.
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

theorem tube_wall_rank_area :
    ∃ a : ℝ, 0 < a ∧ ∀ {S A : Set E3} {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
      {h : E3 → ℝ} {d r M : ℝ} {k : ℕ},
      let P := i.toContinuousLinearMap.adjoint
      ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) → 0 < r →
      (∀ x ∈ A, x ∈ S ∧ P x ∈ ball 0 1 ∧ tubeRank S e P x = (k : ENat) + 1 ∧
        tubeWallPatch S e P h d r M x) → μ A ≤ E a := by
  let c := (surfaceMeasure Plane).real (ball 0 1)
  have hc : 0 < c := white_disk_area_pos zero_lt_one
  have heq : E c = surfaceMeasure Plane (ball 0 1) := by
    refine ENNReal.ofReal_toReal ?_
    intro h
    rw [show c = (surfaceMeasure Plane (ball 0 1)).toReal from rfl, h, ENNReal.toReal_top] at hc
    exact lt_irrefl _ hc
  refine ⟨4 * c,by positivity,?_⟩
  intro S A e i h d r M k P he hi hr hA
  let D := ball (0 : Plane) 1 ∩ ⋃ x ∈ A, ball (P x) r
  let u := tubeWallLift S e P k
  have ho : IsOpen D := isOpen_ball.inter (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball)
  have hsub : A ⊆ u '' D := by
    intro x hx
    obtain ⟨hS,hp,hk,_⟩ := hA x hx
    exact ⟨P x,⟨hp,mem_iUnion₂.mpr ⟨x,hx,mem_ball_self hr⟩⟩,tube_wall_lift he hi hS hk⟩
  have hreg (y) (hy : y ∈ D) : ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 := by
    obtain ⟨x,hx,hy'⟩ := mem_iUnion₂.mp hy.2
    obtain ⟨_,_,hk,_,_,v,_,hv⟩ := hA x hx
    have hu : u =ᶠ[𝓝 y] v := by
      filter_upwards [isOpen_ball.mem_nhds hy'] with z hz
      obtain ⟨hS,hp,_,_,_,hrank,_⟩ := hv z hz
      have hh : u (P (v z)) = v z := tube_wall_lift he hi hS (hrank.trans hk)
      rwa [hp] at hh
    obtain ⟨_,_,_,hd,hn,_⟩ := hv y hy'
    rw [hu.fderiv_eq]
    exact ⟨hd.congr_of_eventuallyEq hu,hn⟩
  refine (measure_mono hsub).trans ((tube_wall_upper_area ho hreg).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),heq]
  norm_num
  exact mul_le_mul_right (measure_mono inter_subset_left) _

theorem tube_wall_disk_cost {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ρ : ℝ} {P : E3 → Plane} {B : Set E3},
      0 < ρ → LipschitzWith 1 P → IsCompact B → (∃ z, ball z (ρ * b / 2) ⊆ P '' B) →
      E (c * ρ ^ 2) ≤ μ B := by
  obtain ⟨c,hc,h⟩ := tube_slab_count
  refine ⟨c * (b / 2) ^ 2,by positivity,?_⟩
  intro ρ P B hρ hp hk hsub
  have h' := h (A := {(0 : E3)}) (V := B) (K := fun _ => B) hp
    (by positivity : 0 < ρ * b / 2) (fun _ _ => ⟨hk,Subset.rfl,hsub⟩)
    (Set.pairwiseDisjoint_singleton _ _) {0} (by simp)
  rw [show c * (b / 2) ^ 2 * ρ ^ 2 = c * (ρ * b / 2) ^ 2 by ring]
  simpa using h'


end RemovableSingularityLean.OneSidedCurvature
