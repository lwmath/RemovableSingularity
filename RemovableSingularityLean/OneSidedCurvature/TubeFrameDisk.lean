/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFramePair
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalProfile
import RemovableSingularityLean.OneSidedCurvature.TubeFrameOrder
import RemovableSingularityLean.OneSidedCurvature.TubeBandCore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# A positive normal height on a fixed intrinsic disk

§6. The two graphs cannot touch. Their small
slopes and central separation give the height range needed to
intersect the second graph along the normals of the first.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

@[expose] def tubeFixedDisk (T : Set E3) (c e : E3) (a t : ℝ) : Prop :=
  ∃ (i : Plane →ₗᵢ[ℝ] E3) (u v H : Plane → ℝ),
    let g := fun x => c + a • (i x + u x • e)
    let n := fun x => normalize (e - i (gradient u x))
    ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧
    tubeWallUnit T c e a i u ∧ tubeWallUnit T c e a i v ∧
    u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧ v 0 = t / a ∧
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4)) ∧
    g 0 = c ∧ H 0 = t / a ∧ g 0 + (a * H 0) • n 0 = c + t • e ∧
    (∀ p : E3, intrinsicEDist T c p < ENNReal.ofReal (a / 2) → ∃ z ∈ D, g z = p) ∧
    (∀ x ∈ D, ContDiffAt ℝ 1 H x ∧ 0 < H x ∧
      H x ∈ Icc ((v x - u x) / 2) (6 * (v x - u x)) ∧
      (n x = gapBaseNormal T (g x) (g x) ∨ n x = -gapBaseNormal T (g x) (g x)) ∧
      g x + (a * H x) • n x ∈ T) ∧
    ∀ {ε γ : ℝ}, ε ∈ Ioc (0:ℝ) (1 / 4) → tubeWallSmall (v - u) (3 / 4) γ ε →
      ∀ x ∈ D, ‖fderiv ℝ H x‖ ≤ 786 * ε

theorem tube_frame_disk {T Ω : Set E3} {c e m : E3} {R ρ t : ℝ}
    (hT : embedded_surface T) (hp : proper_in T Ω) (hc : c ∈ T)
    (hy : c + t • e ∈ T) (hR : 0 < R) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hr : ρ ≤ cappedRadius T R c) (hr' : ρ ≤ cappedRadius T R (c + t • e))
    (hΩ : closedBall c ρ ⊆ Ω) (hΩ' : closedBall (c + t • e) ρ ⊆ Ω)
    (he : e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c)
    (hm : m = gapBaseNormal T (c + t • e) (c + t • e) ∨
      m = -gapBaseNormal T (c + t • e) (c + t • e))
    (htilt : ‖m - e‖ ≤ 1 / 32)
    (ht : 0 < t) (ht' : t ≤ ρ * (1 / 8192) / 16) :
    tubeFixedDisk T c e (ρ * (1 / 8192)) t := by
  let a := ρ * (1 / 8192)
  have ha : 0 < a := mul_pos hρ.1 (by norm_num)
  obtain ⟨i,u,v,hn,hi,hu,hv,hu0,hd0,hv0,hdu,hdv,hl⟩ :=
    tube_frame_pair hT hp hc hy hR hρ hr hr' hΩ hΩ' he hm htilt
  have h0 : v 0 = t / a := hv0
  have hv' : v 0 ≤ 1 / 16 := by
    rw [h0,div_le_iff₀ ha]
    change t ≤ a / 16 at ht'
    linarith only [ht']
  have hord := tube_frame_order ha hn hi hu hv (by rw [hu0,h0]; exact div_pos ht ha)
  have hgap (x) (hx : x ∈ ball (0:Plane) 1) : v x - u x ∈ Ioc (0:ℝ) (1 / 4) := by
    refine ⟨sub_pos.mpr (hord _ hx),?_⟩
    have H := (convex_ball (0:Plane) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hu.1 z hz).differentiableAt (by decide)) hdu hx (mem_ball_self zero_lt_one)
    have K := (convex_ball (0:Plane) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hv.1 z hz).differentiableAt (by decide)) hdv (mem_ball_self zero_lt_one) hx
    rw [hu0,zero_sub,norm_neg,zero_sub,norm_neg,Real.norm_eq_abs] at H
    rw [sub_zero,Real.norm_eq_abs] at K
    linarith only [(abs_le.mp H).1,(abs_le.mp K).2,mem_ball_zero_iff.mp hx,hv']
  have hs : D ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hgrad (x) (hx : x ∈ ball (0:Plane) 1) : ‖gradient u x‖ ≤ 1 / 4 := by
    rw [gradient,(toDual ℝ Plane).symm.norm_map]
    exact (hdu x hx).trans (by norm_num)
  obtain ⟨H,hH0,hH,hder⟩ := tube_normal_profile hT ha hn hi hu hv hgrad hl hu0 hd0
    (fun z hz => hgap z (hs hz))
  refine ⟨i,u,v,H,?_⟩
  intro g n
  have hg : g 0 = c := by simp [g,hu0]
  refine ⟨hn,hi,hu,hv,hu0,hd0,hv0,fun z hz => ⟨hdu z hz,hdv z hz,hgap z hz⟩,
    hg,hH0.trans h0,?_,?_,?_,fun hε hsmall => hder hε hsmall⟩
  · have hn0 : n 0 = e := by simp [n,gradient,hd0,NormedSpace.normalize,hn]
    change g 0 + (a * H 0) • n 0 = _
    rw [hg,hH0,h0,mul_div_cancel₀ _ ha.ne',hn0]
  · intro p h
    apply tube_band_core ha (by norm_num : (0:ℝ) < 1 / 2) (by norm_num) hn hi hu p
    change intrinsicEDist T (g 0) p < ENNReal.ofReal (a * (1 / 2))
    rw [hg,mul_one_div]
    exact h
  intro x hx
  obtain ⟨hc,hb,hdir,hmem⟩ := hH x hx
  exact ⟨hc,(half_pos (hgap x (hs hx)).1).trans_le hb.1,hb,hdir,hmem⟩

end RemovableSingularityLean.OneSidedCurvature
