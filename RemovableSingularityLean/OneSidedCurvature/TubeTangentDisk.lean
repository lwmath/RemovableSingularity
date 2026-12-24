/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import RemovableSingularityLean.OneSidedCurvature.MassScaleGraph
import RemovableSingularityLean.OneSidedCurvature.MassGraphBounds
import RemovableSingularityLean.LocalGeometry.TangentScale
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A reference disk at a fraction of the capped radius

§6. Lift in the intrinsic ball of radius ρ/8. In units
of ρ the tangent graph has Hessian at most 54 and derivative zero
at the center. This gives slope below one on the entire chosen disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry RemovalCriteria
open scoped ENNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => (1 / 2048 : ℝ)

theorem tube_tangent_disk {T Ω : Set E3} {c : E3} {R ρ : ℝ}
    (hT : embedded_surface T) (hp : proper_in T Ω) (hc : c ∈ T)
    (hR : 0 < R) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hr : ρ ≤ cappedRadius T R c)
    (hΩ : closedBall c ρ ⊆ Ω) :
    let n := gapBaseNormal T c c
    ‖n‖ = 1 ∧ ∃ (i : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
      (∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) ∧ v 0 = 0 ∧ fderiv ℝ v 0 = 0 ∧
      ∀ z ∈ ball 0 s₀, ContDiffAt ℝ 2 v z ∧ ‖fderiv ℝ v z‖ ≤ 1 / 32 ∧
        ‖fderiv ℝ (fderiv ℝ v) z‖ ≤ 54 ∧ c + ρ • (i z + v z • n) ∈ T := by
  intro n
  let Q := ρ⁻¹
  have hq : 0 < Q := inv_pos.mpr hρ.1
  let r := 1 / (8 * Q)
  have heq : r = ρ / 8 := by unfold r Q; rw [one_div,mul_inv,inv_inv,mul_comm,div_eq_mul_inv]
  have hpos : 0 < r := by rw [heq]; exact div_pos hρ.1 (by norm_num)
  have hr' : r ≤ 1 := by rw [heq]; linarith only [hρ.2]
  have hball (x) (hx : x ∈ T) (hd : intrinsicEDist T c x ≤ ENNReal.ofReal r) :
      gapBaseCurvature T x ≤ 2 * Q := by
    have H := gapBaseCurvature_le_of_intrinsicEDist_le_half hT hR hc hx
      (hd.trans (ENNReal.ofReal_le_ofReal (by rw [heq]; linarith only [hr,hρ.1])))
    rw [show 2 * Q = 2 / ρ from (div_eq_mul_inv _ _).symm]
    exact H.trans (div_le_div_of_nonneg_left (by norm_num) hρ.1 hr)
  have hK := hp.isCompact_inter (isCompact_closedBall c ρ) hΩ
  obtain ⟨i,u,hu⟩ := exists_uniform_tangent_disk hT hc hK inter_subset_left hpos hr'
    (C := 1) zero_le_one (fun x hx hd => by
      have H := (edist_le_intrinsicEDist T c x).trans hd.le
      rw [edist_dist,dist_comm,ENNReal.ofReal_le_ofReal_iff hpos.le] at H
      exact ⟨hx,mem_closedBall.mpr (H.trans (by rw [heq]; linarith only [hρ.1]))⟩)
    (fun x hx hd => by
      unfold r
      rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 8 * Q),mul_one]
      exact (hball x hx hd.le).trans (by linarith only [hq]))
  have hrad : tangentFraction 1 * r = s₀ / Q := by
    unfold r
    rw [div_mul_eq_div_div, ← mul_div_assoc]
    norm_num [tangentFraction]
  rw [hrad] at hu
  obtain ⟨hn,ho,h0,hd,hc2,hdu,_,P,_,hP,hG,_⟩ := hu
  obtain ⟨v,hi,hv0,hdv,hv⟩ := mass_scale_graph (S := T) (p := c) (s := s₀)
    (i := i) (P := P) (u := u) hq hn ho h0 hd hc2 hdu hP (fun a ha =>
      ⟨(hG a ha).1, (hG a ha).2.1, (hG a ha).2.2.2.1⟩)
  have hbounds := mass_graph_bounds (p := c) (i := i) (u := v) (s := s₀)
    hT hq (by norm_num) hn hi hv0 hball (fun y hy =>
      ⟨(hv y hy).1, (hv y hy).2.1, (hv y hy).2.2.1⟩)
  have hH (z) (hz : z ∈ ball 0 s₀) : ‖fderiv ℝ (fderiv ℝ v) z‖ ≤ 54 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun b hb => ?_
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun d hd' => ?_
    rw [Real.norm_eq_abs]
    exact (hbounds z hz).2 b d hb hd'
  refine ⟨hn,i,v,hi,hv0,hdv,?_⟩
  intro z hz
  have hl := (convex_ball (0 : Plane) s₀).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => ((hv x hx).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero) hH (mem_ball_self (by norm_num)) hz
  rw [hdv,sub_zero,sub_zero] at hl
  refine ⟨(hv z hz).1,by linarith only [hl,mem_ball_zero_iff.mp hz],hH z hz,?_⟩
  simpa only [Q,inv_inv] using (hv z hz).2.2.1

end RemovableSingularityLean.OneSidedCurvature
