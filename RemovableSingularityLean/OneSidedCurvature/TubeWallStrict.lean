/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallLift
public import RemovableSingularityLean.OneSidedCurvature.TubeWallHole
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-!
# Geometry of the stricter rank domain

§4. Apply continuation to both pairs of thresholds.
On the stricter domain the graph and its missing disk have the
same rank, with the original capped radius used throughout.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_wall_strict {S K : Set E3} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {h : E3 → ℝ} {d ρ r C Λ : ℝ} {D D₀ : Set Plane} {k : ℕ} {x : Plane}
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n,v⟫ = 0 ↔ ∃ z, i z = v)
    (hs : embedded_surface S) (hh : ∀ x ∈ S, ContDiffAt ℝ 2 h x)
    (ho : IsOpen D) (hc : Convex ℝ D₀) (hball : ∀ y ∈ D₀, ball y r ⊆ D)
    (hk : IsCompact K) (hks : K ⊆ S)
    (hρ : 0 < ρ) (hr : r ∈ Ioc (0 : ℝ) ρ) (hC : 1 ≤ C) (hΛ : C < Λ) :
    let P := i.toContinuousLinearMap.adjoint
    let A := tubeWallDomain S n P h d (2 * ρ) (ρ ^ 2) D k
    let A' := tubeWallDomain S n P h d (4 * ρ) (ρ ^ 2 / Λ) D k
    let u := tubeWallLift S n P k
    (∀ y ∈ S, P y ∈ D → h y ≤ ρ ^ 2 → y ∈ K) →
    (∀ y ∈ S, P y ∈ D → ρ ≤ cappedRadius S d y → h y ≤ ρ ^ 2 →
      tubeWallPatch S n P h d r C y) →
    ¬ D₀ ⊆ A → x ∈ A' ∩ D₀ →
    IsOpen A' ∧ (∃ z ∈ D₀, Disjoint (ball z r) A') ∧
    (∀ y ∈ A', u y ∈ S ∧ P (u y) = y ∧ u '' A' ∈ 𝓝[S] (u y) ∧
      ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2) ∧
    ∀ y ∈ frontier A' ∩ D, ContinuousAt (h ∘ u) y ∧ u y ∈ S ∧ P (u y) = y ∧
      tubeRank S n P (u y) = (k : ENat) + 1 ∧ 4 * ρ ≤ cappedRadius S d (u y) ∧
      h (u y) ≤ ρ ^ 2 / Λ ∧ (cappedRadius S d (u y) = 4 * ρ ∨ h (u y) = ρ ^ 2 / Λ) := by
  intro P A A' u hcover hpatch hnot hx
  have hh' : ContinuousOn h S := fun y hy => (hh y hy).continuousAt.continuousWithinAt
  have hp (y) (hy : y ∈ S) (hp : P y ∈ D) (ht : 2 * ρ ≤ cappedRadius S d y)
      (hH : h y ≤ ρ ^ 2) := hpatch y hy hp (by linarith only [ht,hρ]) hH
  obtain ⟨hopen,hlift⟩ := tube_wall_domain hs hh' P.continuous ho hk hks hcover hr.1 hp k
  obtain ⟨z,hz,_,_,hmiss⟩ := tube_wall_hole hn hi hρ hr hC hΛ hopen hlift hp
    hc.isPreconnected hball hnot ⟨x,hx⟩
  have hle := div_le_self (sq_nonneg ρ) (hC.trans hΛ.le)
  have hp' (y) (hy : y ∈ S) (hp : P y ∈ D) (ht : 4 * ρ ≤ cappedRadius S d y)
      (hH : h y ≤ ρ ^ 2 / Λ) := hpatch y hy hp (by linarith only [ht,hρ]) (hH.trans hle)
  obtain ⟨hopen',hlift'⟩ := tube_wall_domain hs hh' P.continuous ho hk hks
    (fun y hy hyD hH => hcover y hy hyD (hH.trans hle)) hr.1 hp' k
  obtain ⟨hbd,hg⟩ := tube_wall_continue hn hi hr.1 hh hp' hopen' hlift'
  refine ⟨hopen',⟨z,hz,hmiss⟩,hg,?_⟩
  intro y hy
  obtain ⟨hyS,hp,hk,ht,hH,heq,_,_,hd⟩ := hbd y ⟨frontier_subset_closure hy.1,hy.2⟩
  exact ⟨hd.continuousAt,hyS,hp,hk,ht,hH,heq hy.1⟩


end RemovableSingularityLean.OneSidedCurvature
