/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallLift

/-!
# The complete graph of a rank on an inner open set

§4. Each local horizontal section agrees with the fixed rank
lift near its center. Local constancy of the rank on the original
surface makes the image of the inner open set relatively open.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {S : Set E3} {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
local notation "P" => i.toContinuousLinearMap.adjoint

theorem tube_wall_whole (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    {h : E3 → ℝ} {d t H r C : ℝ} {D D₀ : Set Plane} {k : ℕ} (hr : 0 < r)
    (ho : IsOpen D₀) (hsub : D₀ ⊆ tubeWallDomain S e P h d t H D k)
    (hpatch : ∀ x ∈ S, P x ∈ D₀ → t < cappedRadius S d x → h x < H →
      tubeWallPatch S e P h d r C x) :
    let u := tubeWallLift S e P k
    ∀ y ∈ D₀, u y ∈ S ∧ P (u y) = y ∧ u '' D₀ ∈ 𝓝[S] (u y) ∧
      ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 ∧ h (u y) < H := by
  intro u y hy
  obtain ⟨_, x, hx, rfl, hk, ht, hH⟩ := hsub hy
  obtain ⟨_, hloc, v, _, hv⟩ := hpatch x hx hy ht hH
  have heq : u =ᶠ[𝓝 (P x)] v := by
    filter_upwards [ball_mem_nhds (P x) hr] with z hz
    obtain ⟨hs, hp, _, _, _, hkv, _⟩ := hv z hz
    have hu : u (P (v z)) = v z := tube_wall_lift he hi hs (hkv.trans hk)
    rwa [hp] at hu
  obtain ⟨_, _, _, hc, hd, _⟩ := hv (P x) (mem_ball_self hr)
  rw [show u (P x) = x from tube_wall_lift he hi hx hk, heq.fderiv_eq]
  refine ⟨hx, rfl, ?_, hc.congr_of_eventuallyEq heq, hd, hH⟩
  filter_upwards [self_mem_nhdsWithin, hloc,
    mem_nhdsWithin_of_mem_nhds ((ho.preimage (P).continuous).mem_nhds hy)] with z hz hzk hzp
  exact ⟨P z, hzp, tube_wall_lift he hi hz (hzk.trans hk)⟩

end RemovableSingularityLean.OneSidedCurvature
