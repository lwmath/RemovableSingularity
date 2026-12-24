/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabProjection
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabInverse
import RemovableSingularityLean.LocalGeometry.TangentLift
import RemovableSingularityLean.LocalGeometry.TangentSection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sections of the small-tilt region over horizontal disks

§4. Every continuous horizontal section in
the good region is a regular graph there. An intrinsic ball lying
in this region and in a compact part of the surface supplies a
section on the horizontal disk of a quarter of its radius.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open InnerProductSpace Metric RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {e : E3} {w : E3 → ℝ} {i : Plane →ₗᵢ[ℝ] E3}
local notation "P" => i.toContinuousLinearMap.adjoint

open scoped NNReal
theorem tube_slab_charts (hs : embedded_surface S)
    (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hw : ∀ y ∈ S, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e))
    (hd : ∀ y ∈ S, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) :
    let G := {y ∈ S | tubeTilt S e w y < 1 / 8}
    (∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z) ∧
    (∀ {D : Set Plane} {u : Plane → E3}, IsOpen D → ContinuousOn u D →
      (∀ y ∈ D, u y ∈ G ∧ P (u y) = y) →
      ∀ y ∈ D, ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2) ∧
    ∀ {x : E3} {K : Set E3} {t : ℝ}, x ∈ S → IsCompact K → K ⊆ S → 0 < t →
      (∀ y ∈ S, intrinsicEDist S x y < E t → y ∈ K ∩ G) →
      ∃ u : Plane → E3, u (P x) = x ∧ ContinuousOn u (ball (P x) (t / 4)) ∧
        ∀ y ∈ ball (P x) (t / 4), u y ∈ G ∧ P (u y) = y := by
  intro G
  have hgs : G ⊆ S := fun _ h => h.1
  have hcf := (weight_tilt hs he hw hd 0).1
  have hb (q) (hq : q ∈ G) :
      ∀ᶠ z in 𝓝[S] q, ∀ v : E3, ⟪gapBaseNormal S z z,v⟫ = 0 → ‖v‖ ≤ 2 * ‖P v‖ := by
    filter_upwards [self_mem_nhdsWithin,(hcf q hq.1).eventually (gt_mem_nhds hq.2)]
      with z hz hz'
    exact tube_slab_projection hs hz he hi (hw z hz) (hd z hz) hz'
  have hg (q) (hq : q ∈ G) : ∃ g : Plane → E3,
      ContDiffAt ℝ 2 g (P q) ∧ ‖fderiv ℝ g (P q)‖ ≤ 2 ∧
      ∀ᶠ z in 𝓝[G] q, g (P z) = z := by
    obtain ⟨g,r,hr,hg,hl,_,_,hl'⟩ := tube_slab_inverse hs hq.1 (hb q hq) 0
    simp only [map_zero,sub_zero] at hg hl hl'
    have hder := norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds (P q) hr) hl
    rw [NNReal.coe_ofNat] at hder
    exact ⟨g,hg,hder,hl'.filter_mono (nhdsWithin_mono _ hgs)⟩
  refine ⟨fun q hq => (hg q hq).imp fun _ h => h.2.2,?_,?_⟩
  · intro D u ho hu hm y hy
    obtain ⟨g,hg',hb',hl⟩ := hg (u y) (hm y hy).1
    rw [(hm y hy).2] at hg' hb'
    have hlim : Tendsto u (𝓝 y) (𝓝[G] (u y)) := tendsto_nhdsWithin_iff.mpr
      ⟨hu.continuousAt (ho.mem_nhds hy),(eventually_mem_set.mpr
        (ho.mem_nhds hy)).mono fun _ hz => (hm _ hz).1⟩
    have heq : g =ᶠ[𝓝 y] u := by
      filter_upwards [hlim.eventually hl,ho.mem_nhds hy] with z hz hz'
      rwa [(hm z hz').2] at hz
    exact ⟨hg'.congr_of_eventuallyEq heq.symm,by rwa [← heq.fderiv_eq]⟩
  intro x K t hx hk hks ht hball
  have hP := lipschitz_tangent_projection («P» := P)
    ((ContinuousLinearMap.adjoint.norm_map _).le.trans i.norm_toContinuousLinearMap_le) x
  obtain ⟨F,hF,hc,hm,_⟩ := exists_tangentLiftSection hx ht hP (sub_self _) hk hks
    (fun q hq hq' => (hball q hq hq').1) (by
      intro q hq hq'
      obtain ⟨g,r,hr,_,hl,hg',hp,hl'⟩ :=
        tube_slab_inverse hs hq (hb q (hball q hq hq').2) x
      exact ⟨g,r,hr,hl,hg',hp,hl'⟩)
  have hmap : MapsTo (fun y => y - P x) (ball (P x) (t / 4)) (ball 0 (t / 4)) := by
    intro y hy
    rw [mem_ball_zero_iff,← dist_eq_norm]
    exact hy
  refine ⟨fun y => F (y - P x),by simp only [sub_self,hF],
    hc.comp (continuousOn_id.sub continuousOn_const) hmap,?_⟩
  intro y hy
  obtain ⟨h₁,h₂,h₃⟩ := hm _ (hmap hy)
  exact ⟨(hball _ h₁ h₃).2,sub_left_inj.mp h₂⟩


end RemovableSingularityLean.OneSidedCurvature
