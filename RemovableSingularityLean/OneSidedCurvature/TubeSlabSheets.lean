/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabGraphs
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabClosed
import RemovableSingularityLean.OneSidedCurvature.TubeSlabUnique
import RemovableSingularityLean.OneSidedCurvature.WeightTilt
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Tactic.Choose

/-!
# Finite ordered sections of the slab

§4. Index the sections by the actual fiber
over the disk center. On every other fiber this gives the same
strict height order. Each individual graph is open in the surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric RemovalCriteria InnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_slab_sheets {S : Set E3} {e : E3} {w : E3 → ℝ}
    {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {R : ℝ} (hs : embedded_surface S)
    (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hw : ∀ y ∈ S, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e))
    (hd : ∀ y ∈ S, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) (hR : 0 < R) (hμ : μ S < ⊤) :
    let P := i.toContinuousLinearMap.adjoint
    let D := ball p R
    let G := {y ∈ S | tubeTilt S e w y < 1 / 8}
    let A := {x ∈ S | P x = p}
    {x ∈ S | P x ∈ D} ⊆ tubeSlabWhole G P D →
    A.Finite ∧ ∃ u : E3 → Plane → E3,
      (∀ a ∈ A, u a p = a) ∧
      (∀ a ∈ A, ∀ y ∈ D, u a y ∈ S ∧ P (u a y) = y ∧
        ContDiffAt ℝ 2 (u a) y ∧ ‖fderiv ℝ (u a) y‖ ≤ 2 ∧ u a '' D ∈ 𝓝[S] (u a y)) ∧
      (∀ y ∈ D, ∀ x ∈ S, P x = y → ∃! a, a ∈ A ∧ u a y = x) ∧
      ∀ a ∈ A, ∀ b ∈ A, ⟪e,a⟫ < ⟪e,b⟫ → ∀ y ∈ D, ⟪e,u a y⟫ < ⟪e,u b y⟫ := by
  intro P D G A hwhole
  have hp : p ∈ D := mem_ball_self hR
  have hgs : G ⊆ S := fun _ h => h.1
  obtain ⟨hloc,hreg,_⟩ := tube_slab_charts hs he hi hw hd
  have hfin := (tube_slab_closed (p := p) P.continuous (white_projection_lipschitz i)
    hloc hR ((measure_mono hgs).trans_lt hμ)).1
  have hcent (a) (ha : a ∈ A) : ∃ v : Plane → E3, v p = a ∧ ContinuousOn v D ∧
      ∀ y ∈ D, v y ∈ G ∧ P (v y) = y := by
    obtain ⟨v,hv,h⟩ := (hwhole (show a ∈ {x ∈ S | P x ∈ D} from ⟨ha.1,ha.2.symm ▸ hp⟩)).2
    exact ⟨v,ha.2 ▸ hv,h⟩
  choose! u hu hc hm using hcent
  refine ⟨hfin.subset (fun a ha => ⟨hwhole ⟨ha.1,ha.2.symm ▸ hp⟩,ha.2⟩),u,hu,?_,?_,?_⟩
  · intro a ha y hy
    obtain ⟨hg,hpy⟩ := hm a ha y hy
    obtain ⟨hd',hb⟩ := hreg isOpen_ball (hc a ha) (hm a ha) y hy
    refine ⟨hg.1,hpy,hd',hb,?_⟩
    obtain ⟨g,hg'⟩ := hloc _ hg
    have hgS : G ∈ 𝓝[S] (u a y) := by
      filter_upwards [self_mem_nhdsWithin,
        ((weight_tilt hs he hw hd 0).1 _ hg.1).eventually (gt_mem_nhds hg.2)] with z hz hz'
      exact ⟨hz,hz'⟩
    have ht : Tendsto P (𝓝[S] (u a y)) (𝓝[D] y) := by
      rw [isOpen_ball.nhdsWithin_eq hy]
      simpa only [hpy] using (P.continuous.continuousWithinAt (x := u a y) (s := S)).tendsto
    have ht' : Tendsto (u a ∘ P) (𝓝[S] (u a y)) (𝓝[G] (u a y)) :=
      (((hc a ha) y hy).tendsto_nhdsWithin (fun _ hz => (hm a ha _ hz).1)).comp ht
    filter_upwards [ht.eventually self_mem_nhdsWithin,ht'.eventually hg',
      hg'.filter_mono (nhdsWithin_le_of_mem hgS)] with z hz h₁ h₂
    exact ⟨P z,hz,h₁.symm.trans ((congrArg g (hm a ha _ hz).2).trans h₂)⟩
  · intro y hy x hx hpx
    obtain ⟨v,hv,hcv,hmv⟩ := (hwhole (show x ∈ {x ∈ S | P x ∈ D} from ⟨hx,hpx.symm ▸ hy⟩)).2
    rw [hpx] at hv
    have ha : v p ∈ A := ⟨(hmv _ hp).1.1,(hmv _ hp).2⟩
    refine ⟨v p,⟨ha,?_⟩,?_⟩
    · exact (tube_slab_unique hloc (convex_ball _ _) (hc _ ha) hcv (hm _ ha) hmv hp
        (hu _ ha) hy).trans hv
    · rintro b ⟨hb,hby⟩
      exact (hu b hb).symm.trans (tube_slab_unique hloc (convex_ball _ _) (hc _ hb) hcv
        (hm _ hb) hmv hy (hby.trans hv.symm) hp)
  · intro a ha b hb hab y hy
    by_contra! hle
    let f := fun z => ⟪e,u a z⟫ - ⟪e,u b z⟫
    have hcont : ContinuousOn f D :=
      (continuousOn_const.inner (hc a ha)).sub (continuousOn_const.inner (hc b hb))
    have hneg : f p < 0 := by simpa [f,hu a ha,hu b hb] using sub_neg.mpr hab
    obtain ⟨z,hz,hz'⟩ := (convex_ball p R).isPreconnected.intermediate_value hp hy hcont
      (show (0 : ℝ) ∈ Icc (f p) (f y) from ⟨hneg.le,sub_nonneg.mpr hle⟩)
    have h₁ := congrArg i ((hm a ha z hz).2.trans (hm b hb z hz).2.symm)
    have h₂ : ⟪e,u a z⟫ = ⟪e,u b z⟫ := sub_eq_zero.mp hz'
    rw [white_projection_split he hi,white_projection_split he hi,h₂] at h₁
    have heq := tube_slab_unique hloc (convex_ball _ _) (hc a ha) (hc b hb)
      (hm a ha) (hm b hb) hz (sub_left_inj.mp h₁) hp
    rw [hu a ha,hu b hb] at heq
    exact hab.ne (congrArg (fun v => ⟪e,v⟫) heq)


end RemovableSingularityLean.OneSidedCurvature
