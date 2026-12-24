/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallDomain

/-!
# Single-valued continuation of a horizontal section

§4. Select the point on the original surface by its
finite rank. One choice works for both domains and agrees locally
with the same C² graph even at an interior boundary point.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The selected lift has a specified value only where the rank exists. -/
@[expose] noncomputable def tubeWallLift (S : Set E3) (e : E3) (P : E3 → Plane)
    (k : ℕ) (y : Plane) : E3 := by
  classical
  exact if h : ∃ x ∈ S, P x = y ∧ tubeRank S e P x = (k : ENat) + 1 then
    Classical.choose h else 0

variable {S : Set E3} {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
local notation "P" => i.toContinuousLinearMap.adjoint

theorem tube_wall_lift (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    {k : ℕ} {x : E3} (hx : x ∈ S) (hk : tubeRank S e P x = (k : ENat) + 1) :
    tubeWallLift S e P k (P x) = x := by
  classical
  have h : ∃ z ∈ S, P z = P x ∧ tubeRank S e P z = (k : ENat) + 1 := ⟨x,hx,rfl,hk⟩
  rw [tubeWallLift,dite_eq_left h]
  obtain ⟨hz,hp,hr⟩ := Classical.choose_spec h
  exact tube_rank_unique he hi hz hx hp (hr.trans hk.symm) (by rw [hr]; simp)

theorem tube_wall_continue (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    {h : E3 → ℝ} {d t H r C : ℝ} {D : Set Plane} {k : ℕ} (hr : 0 < r)
    (hh : ∀ x ∈ S, ContDiffAt ℝ 2 h x)
    (hpatch : ∀ x ∈ S, P x ∈ D → t ≤ cappedRadius S d x → h x ≤ H →
      tubeWallPatch S e P h d r C x)
    (ho : IsOpen (tubeWallDomain S e P h d t H D k))
    (hlift : ∀ y ∈ closure (tubeWallDomain S e P h d t H D k) ∩ D, ∃ x ∈ S, P x = y ∧
      tubeRank S e P x = (k : ENat) + 1 ∧ t ≤ cappedRadius S d x ∧ h x ≤ H ∧
      (y ∈ frontier (tubeWallDomain S e P h d t H D k) → cappedRadius S d x = t ∨ h x = H)) :
    let A := tubeWallDomain S e P h d t H D k
    let u := tubeWallLift S e P k
    (∀ y ∈ closure A ∩ D, u y ∈ S ∧ P (u y) = y ∧
      tubeRank S e P (u y) = (k : ENat) + 1 ∧ t ≤ cappedRadius S d (u y) ∧ h (u y) ≤ H ∧
      (y ∈ frontier A → cappedRadius S d (u y) = t ∨ h (u y) = H) ∧
      ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 ∧ ContDiffAt ℝ 2 (h ∘ u) y) ∧
    (∀ y ∈ A, u y ∈ S ∧ P (u y) = y ∧ u '' A ∈ 𝓝[S] (u y) ∧
      ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2) := by
  intro A u
  have hreg (y) (hy : y ∈ closure A ∩ D) :
      u y ∈ S ∧ P (u y) = y ∧ tubeRank S e P (u y) = (k : ENat) + 1 ∧
      t ≤ cappedRadius S d (u y) ∧ h (u y) ≤ H ∧
      (y ∈ frontier A → cappedRadius S d (u y) = t ∨ h (u y) = H) ∧
      ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 ∧ ContDiffAt ℝ 2 (h ∘ u) y := by
    obtain ⟨x,hx,rfl,hk,ht,hH,hbd⟩ := hlift y hy
    have hux : u (P x) = x := tube_wall_lift he hi hx hk
    obtain ⟨_,_,v,_,hv⟩ := hpatch x hx hy.2 ht hH
    have heq : u =ᶠ[𝓝 (P x)] v := by
      filter_upwards [ball_mem_nhds (P x) hr] with z hz
      obtain ⟨hS,hp,_,_,_,hrank,_⟩ := hv z hz
      have hh' : u (P (v z)) = v z := tube_wall_lift he hi hS (hrank.trans hk)
      rwa [hp] at hh'
    obtain ⟨_,_,_,hd,hn,_⟩ := hv (P x) (mem_ball_self hr)
    have hu := hd.congr_of_eventuallyEq heq
    have hcomp := (hh (u (P x)) (hux.symm ▸ hx)).comp (P x) hu
    rw [hux,heq.fderiv_eq]
    exact ⟨hx,rfl,hk,ht,hH,hbd,hu,hn,hcomp⟩
  refine ⟨hreg,?_⟩
  intro y hy
  obtain ⟨hx,hp,hk,ht,hH,_,hd,hn,_⟩ := hreg y ⟨subset_closure hy,hy.1⟩
  refine ⟨hx,hp,?_,hd,hn⟩
  have hpy : P (u y) ∈ A := hp.symm ▸ hy
  have hevent := (hpatch (u y) hx hpy.1 ht hH).2.1
  filter_upwards [self_mem_nhdsWithin,hevent,mem_nhdsWithin_of_mem_nhds
    ((P).continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hpy))] with z hz hzz hpz
  exact ⟨P z,hpz,tube_wall_lift he hi hz (hzz.trans hk)⟩


end RemovableSingularityLean.OneSidedCurvature
