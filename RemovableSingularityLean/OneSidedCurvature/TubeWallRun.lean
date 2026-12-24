/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallNext
import Mathlib.Tactic.Linarith

/-!
# Following a point through finitely many restrictions

§4. At each step take the actual remainder and
transfer its local surface properties. A point lost at any step
has a section on a fixed disk in the initial surface.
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

/-- A graph in the initial surface over the disk centered at the projection. -/
@[expose] def tubeWallGraph (S : Set E3) (P : E3 → Plane) (x : E3) (d : ℝ) : Prop :=
  let D := ball (P x) d
  ∃ u : Plane → E3, u (P x) = x ∧ ∀ y ∈ D, u y ∈ S ∧ P (u y) = y ∧
    u '' D ∈ 𝓝[S] (u y) ∧ ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2

private theorem lost_section {S T : Set E3} {P : E3 → Plane} {h : E3 → ℝ}
    {x : E3} {p : Plane} {r d Z : ℝ} (ht : T ⊆ S) (ho : ∀ y ∈ T, T ∈ 𝓝[S] y)
    (hp : Continuous P) (hb : ball (P x) d ⊆ ball p r)
    (hx : x ∈ tubeWallRemoved T P h (ball p r) Z) :
    tubeWallGraph S P x d := by
  obtain ⟨_,u,he,hu⟩ := hx
  refine ⟨u,he,?_⟩
  intro y hy
  obtain ⟨hT,hp',himg,hd,hn,_⟩ := hu y (hb hy)
  refine ⟨ht hT,hp',?_,hd,hn⟩
  have hpy : P (u y) ∈ ball (P x) d := hp'.symm ▸ hy
  filter_upwards [nhdsWithin_le_of_mem (ho _ hT) himg,mem_nhdsWithin_of_mem_nhds
    (hp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hpy))] with z hz hpz
  obtain ⟨v,hv,rfl⟩ := hz
  exact ⟨v,(hu v hv).2.1 ▸ (show P (u v) ∈ ball (P x) d from hpz),rfl⟩

theorem tube_wall_run {F : E3 → E3 → ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ}
    {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {r d Z : ℝ} {k : ℕ}
    {V : ℕ → Set E3} {a : ℕ → ℝ}
    (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hr : 0 < r) (hd : 0 < d) (hZ : 0 < Z)
    (hh : ContinuousOn (graphHeight e w) U)
    (htop : ∀ z ∈ U, graphHeight e w z < Z) (hμ : μ S < ⊤)
    (hs : tubeWallStage F S U e (graphHeight e w)) (h₀ : V 0 = U)
    (hv : ∀ j ≤ k, IsOpen (V j) ∧ V j ⊆ U) :
    let P := i.toContinuousLinearMap.adjoint
    let h := graphHeight e w
    (∀ j < k, r + d ≤ a j ∧ V (j+1) = V j ∩ P ⁻¹' ball p (a j)) →
    ∃ T : ℕ → Set E3, T 0 = S ∧
      (∀ j < k, T (j+1) = tubeWallRemainder (T j) P h (ball p (a j)) Z) ∧
      (∀ j ≤ k, T j ⊆ S ∧ tubeWallStage F (T j) (V j) e h) ∧
      ∀ x ∈ S, P x ∈ closedBall p r → x ∉ T k → tubeWallGraph S P x d := by
  intro P h hstep
  let T : ℕ → Set E3 := Nat.rec (motive := fun _ => Set E3) S (fun j T₀ => tubeWallRemainder T₀ P h (ball p (a j)) Z)
  have hnext (j) : T (j+1) = tubeWallRemainder (T j) P h (ball p (a j)) Z := rfl
  have hall (j) (hj : j ≤ k) : T j ⊆ S ∧ tubeWallStage F (T j) (V j) e h ∧
      (∀ x ∈ T j, T j ∈ 𝓝[S] x) ∧
      ∀ x ∈ S, P x ∈ closedBall p r → x ∉ T j → tubeWallGraph S P x d := by
    induction j with
    | zero =>
      rw [h₀]
      exact ⟨Subset.rfl,hs,fun _ _ => self_mem_nhdsWithin,fun _ hx _ hn => (hn hx).elim⟩
    | succ j ih =>
      obtain ⟨hsub,hst,hop,hlost⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨ha,hv'⟩ := hstep j hj
      obtain ⟨ho,hvu⟩ := hv j (Nat.le_of_succ_le hj)
      have hu : T j ⊆ U := fun _ hx => hvu (hst.2.2.1.1 hx).1
      have hsmall : T (j+1) ⊆ T j := fun _ hx => hx.1.1
      obtain ⟨hl,ht⟩ := tube_wall_next (p := p) he hi ho (hh.mono hvu)
        ((add_pos hr hd).trans_le ha) hZ ((measure_mono hsub).trans_lt hμ) hst
      have hface : V j ∩ P ⁻¹' ball p (a j) ⊆ {y | h y < Z} :=
        fun y hy => htop y (hvu hy.1)
      change tubeWallStage F (T (j+1)) (V j ∩ P ⁻¹' ball p (a j) ∩ {y | h y < Z}) e h at ht
      rw [inter_eq_self_of_subset_left hface,← hv'] at ht
      refine ⟨hsmall.trans hsub,ht,fun x hx =>
        nhdsWithin_le_of_mem (hop x (hsmall hx)) (hl x hx),?_⟩
      intro x hx hpx hx'
      rcases Classical.em (x ∈ T j) with hxj | hxj
      · have hb : ball (P x) d ⊆ ball p (a j) := by
          intro y hy
          apply mem_ball.mpr
          linarith only [dist_triangle y (P x) p,mem_ball.mp hy,mem_closedBall.mp hpx,ha]
        apply lost_section hsub hop P.continuous hb (h := h) (Z := Z)
        by_contra ht'
        exact hx' ⟨⟨hxj,hb (mem_ball_self hd),htop x (hu hxj)⟩,ht'⟩
      · exact hlost x hx hpx hxj
  exact ⟨T,rfl,fun j _ => hnext j,fun j hj => ⟨(hall j hj).1,(hall j hj).2.1⟩,
    (hall k le_rfl).2.2.2⟩


end RemovableSingularityLean.OneSidedCurvature
