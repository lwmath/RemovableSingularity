/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallWhole
import Mathlib.Tactic.Linarith

/-!
# Removing complete graphs over the inner disk

§4. Remove whole sections of speed at most two
lying below the new upper face. If a surviving rank covered the
inner disk, its selected lift would be one of these sections.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Points covered by a complete graph in the smaller tube. -/
@[expose] def tubeWallRemoved (S : Set E3) (P : E3 → Plane) (h : E3 → ℝ)
    (D : Set Plane) (Z : ℝ) : Set E3 :=
  {x | P x ∈ D ∧ ∃ u : Plane → E3, u (P x) = x ∧
    ∀ y ∈ D, u y ∈ S ∧ P (u y) = y ∧ u '' D ∈ 𝓝[S] (u y) ∧
      ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 ∧ h (u y) < Z}

/-- Restrict first, then discard the complete graphs. -/
@[expose] def tubeWallRemainder (S : Set E3) (P : E3 → Plane) (h : E3 → ℝ)
    (D : Set Plane) (Z : ℝ) : Set E3 :=
  {x ∈ S | P x ∈ D ∧ h x < Z} \ tubeWallRemoved S P h D Z

theorem tube_wall_not_whole {S : Set E3} {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {h : E3 → ℝ} {D D₀ : Set Plane} {d ρ r M Z : ℝ} {k : ℕ} {x : E3}
    (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hρ : 0 < ρ) (hr : 0 < r) (ho : IsOpen D₀) (hD : D₀ ⊆ D) (hZ : ρ ^ 2 ≤ Z) :
    let P := i.toContinuousLinearMap.adjoint
    (∀ y ∈ S, P y ∈ D → ρ ≤ cappedRadius S d y → h y ≤ ρ ^ 2 →
      tubeWallPatch S e P h d r M y) →
    x ∈ tubeWallRemainder S P h D₀ Z → tubeRank S e P x = (k : ENat) + 1 →
    ¬ D₀ ⊆ tubeWallDomain S e P h d (2 * ρ) (ρ ^ 2) D k := by
  intro P hpatch hx hk hsub
  have hh := tube_wall_whole he hi hr ho hsub
    (fun y hy hyD ht hH => hpatch y hy (hD hyD) (by linarith) hH.le)
  refine hx.2 ⟨hx.1.2.1,tubeWallLift S e P k,tube_wall_lift he hi hx.1.1 hk,?_⟩
  intro y hy
  obtain ⟨hS,hp,hg,hc,hd,hz⟩ := hh y hy
  exact ⟨hS,hp,hg,hc,hd,hz.trans_le hZ⟩


end RemovableSingularityLean.OneSidedCurvature
