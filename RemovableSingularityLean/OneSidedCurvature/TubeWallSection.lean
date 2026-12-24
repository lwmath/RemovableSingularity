/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallSpread
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabCharts
import Mathlib.Tactic.Ring

/-!
# A horizontal graph at the controlled radius

§4. The tilt stays small on an intrinsic ball about the
center. Properness supplies a compact set for lifting a horizontal
disk, and the local inverse identifies the resulting section with
a relatively open part of the surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_wall_section {L : ℝ} (hL : 0 ≤ L) :
    ∃ a ∈ Ioc (0 : ℝ) (1 / 4), ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {d ρ : ℝ}
      {i : Plane →ₗᵢ[ℝ] E3}, ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → proper_in S U → x ∈ S → closedBall x ρ ⊆ U →
      ρ ∈ Ioc (0 : ℝ) 1 → ρ ≤ cappedRadius S d x → tubeTilt S e w x < 1 / 32 →
      let P := i.toContinuousLinearMap.adjoint
      let D := ball (P x) (a * ρ)
      ∃ u : Plane → E3, u (P x) = x ∧ ContinuousOn u D ∧
        ∀ y ∈ D, u y ∈ S ∧ P (u y) = y ∧ u '' D ∈ 𝓝[S] (u y) ∧
          ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 := by
  obtain ⟨α,ha,hspread⟩ := tube_wall_spread hL
  have ha₁ : α ≤ 1 := ha.2.trans (by norm_num)
  refine ⟨α / 4,⟨div_pos ha.1 (by norm_num),div_le_div_of_nonneg_right ha₁ (by norm_num)⟩,?_⟩
  intro S U e x w d ρ i he hi hw hd hm hs hp hx hu hρ hr hf P D
  have hw' := fun y hy => hw y (hp.1 hy)
  have hd' := fun y hy => hd y (hp.1 hy)
  obtain ⟨hloc,hreg,hchart⟩ := tube_slab_charts hs he hi hw' hd'
  let G := {y ∈ S | tubeTilt S e w y < 1 / 8}
  let K := S ∩ closedBall x ρ
  have hk : IsCompact K := hp.isCompact_inter (isCompact_closedBall x ρ) hu
  have hball (y) (hy : y ∈ S) (hxy : intrinsicEDist S x y < E (α * ρ)) : y ∈ K ∩ G := by
    refine ⟨⟨hy,?_⟩,hy,hspread he hw hd hm hs hx hu hρ hr hf y hy hxy⟩
    have h := (edist_le_intrinsicEDist S x y).trans_lt hxy
    rw [edist_dist,dist_comm,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at h
    exact mem_closedBall.mpr (h.le.trans (mul_le_of_le_one_left hρ.1.le ha₁))
  obtain ⟨u,hux,hc,hsec⟩ := hchart hx hk inter_subset_left (mul_pos ha.1 hρ.1) hball
  rw [show α * ρ / 4 = α / 4 * ρ by ring] at hc hsec
  refine ⟨u,hux,hc,?_⟩
  intro y hy
  obtain ⟨hg,hpy⟩ := hsec y hy
  refine ⟨hg.1,hpy,?_,hreg isOpen_ball hc hsec y hy⟩
  obtain ⟨g,hg'⟩ := hloc _ hg
  have hgS : G ∈ 𝓝[S] (u y) := by
    filter_upwards [self_mem_nhdsWithin,
      ((weight_tilt hs he hw' hd' 0).1 _ hg.1).eventually (gt_mem_nhds hg.2)] with z hz hz'
    exact ⟨hz,hz'⟩
  have ht : Tendsto P (𝓝[S] (u y)) (𝓝[D] y) := by
    rw [isOpen_ball.nhdsWithin_eq hy]
    simpa only [P,hpy] using (P.continuous.continuousWithinAt (x := u y) (s := S)).tendsto
  have ht' : Tendsto (u ∘ P) (𝓝[S] (u y)) (𝓝[G] (u y)) :=
    ((hc y hy).tendsto_nhdsWithin (fun _ hz => (hsec _ hz).1)).comp ht
  filter_upwards [ht.eventually self_mem_nhdsWithin,ht'.eventually hg',
    hg'.filter_mono (nhdsWithin_le_of_mem hgS)] with z hz h₁ h₂
  exact ⟨P z,hz,h₁.symm.trans ((congrArg g (hsec _ hz).2).trans h₂)⟩

end RemovableSingularityLean.OneSidedCurvature
