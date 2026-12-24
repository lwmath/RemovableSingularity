/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFrameScale
public import RemovableSingularityLean.OneSidedCurvature.TubeFrameTangent
public import Mathlib.Analysis.Calculus.Gradient.Basic
import RemovableSingularityLean.OneSidedCurvature.TubeFrameGraph
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Two physical graphs on a common disk

§6. Starting from the lower radius comparison, take new
tangent disks at both centers at the same scale ρ. Changing the
upper frame costs a factor of four in the parameter radius.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry NormedSpace RemovalCriteria Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => (1 / 2048 : ℝ)
local notation "d₀" => (1 / 8192 : ℝ)

theorem tube_frame_pair {T Ω : Set E3} {c e m : E3} {R ρ t : ℝ}
    (hT : embedded_surface T) (hp : proper_in T Ω) (hc : c ∈ T)
    (hy : c + t • e ∈ T) (hR : 0 < R) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hr : ρ ≤ cappedRadius T R c) (hr' : ρ ≤ cappedRadius T R (c + t • e))
    (hΩ : closedBall c ρ ⊆ Ω) (hΩ' : closedBall (c + t • e) ρ ⊆ Ω)
    (he : e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c)
    (hm : m = gapBaseNormal T (c + t • e) (c + t • e) ∨
      m = -gapBaseNormal T (c + t • e) (c + t • e))
    (htilt : ‖m - e‖ ≤ 1 / 32) :
    let a := ρ * d₀
    ∃ (i : Plane →ₗᵢ[ℝ] E3) (u v : Plane → ℝ),
      ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧
      tubeWallUnit T c e a i u ∧ tubeWallUnit T c e a i v ∧
      u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧ v 0 = t / a ∧
      (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32) ∧
      (∀ z ∈ ball 0 1, ‖fderiv ℝ v z‖ ≤ 1 / 12) ∧
      ∀ z ∈ ball 0 1, ∀ w ∈ ball 0 1, ‖gradient u z - gradient u w‖ ≤ 54 * ‖z - w‖ := by
  intro a
  obtain ⟨he',i,f,hi,hf0,hd0,hf⟩ := tube_frame_tangent hT hp hc hR hρ hr hΩ he
  obtain ⟨hn,j,g,hj,hg0,_,hg⟩ := tube_frame_tangent hT hp hy hR hρ hr' hΩ' hm
  obtain ⟨b,hb0,hb⟩ := tube_frame_graph he' hi htilt (fun z hz => (hg z hz).1)
    (fun z hz => (hg z hz).2.1) (by norm_num) hg0 hn hj
  have hd : 0 < d₀ := by norm_num
  have hsub : ball (0:Plane) d₀ ⊆ ball 0 s₀ := ball_subset_ball (by norm_num)
  have heq : s₀ / 4 = d₀ := by norm_num
  rw [heq] at hb
  let u := fun z : Plane => 0 / a + d₀⁻¹ * f (d₀ • z)
  let v := fun z : Plane => t / a + d₀⁻¹ * b (d₀ • z)
  obtain ⟨hu,hdu⟩ := tube_frame_scale (u := f) (c := c) (t := 0)
    hT hρ.1 hd he' hi (by norm_num : (1:ℝ) / 32 ≤ 2)
    (fun z hz => (hf z (hsub hz)).1) (fun z hz => (hf z (hsub hz)).2.1)
    (fun z hz => by simpa only [zero_smul,add_zero] using (hf z (hsub hz)).2.2.2)
  have hmem (z) (hz : z ∈ ball (0:Plane) d₀) :
      c + t • e + ρ • (i z + b z • e) ∈ T := by
    obtain ⟨w,hw,heq'⟩ := (hb z hz).2.2
    rw [heq']
    exact (hg w hw).2.2.2
  obtain ⟨hv,hdv⟩ := tube_frame_scale hT hρ.1 hd he' hi (by norm_num : (1:ℝ) / 12 ≤ 2)
    (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2.1) hmem
  refine ⟨i,u,v,he',hi,hu,hv,by simp [u,hf0],?_,by simp [v,hb0],
    fun z hz => (hdu z hz).2,fun z hz => (hdv z hz).2,?_⟩
  · exact (hdu 0 (mem_ball_self zero_lt_one)).1.trans (by rw [smul_zero,hd0])
  intro z hz w hw
  have hD (x) (hx : x ∈ ball (0:Plane) 1) : fderiv ℝ u x = fderiv ℝ f (d₀ • x) :=
    (hdu x hx).1
  have hx (x) (hx' : x ∈ ball (0:Plane) 1) : d₀ • x ∈ ball (0:Plane) s₀ := by
    apply hsub
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_lt_of_lt_one_right hd (mem_ball_zero_iff.mp hx')
  rw [gradient,gradient,← map_sub,(toDual ℝ Plane).symm.norm_map,hD z hz,hD w hw]
  have hl := (convex_ball (0:Plane) s₀).norm_image_sub_le_of_norm_fderiv_le
    (fun x h => ((hf x h).1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    (fun x h => (hf x h).2.2.1) (hx w hw) (hx z hz)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hd.le] at hl
  linarith only [hl,norm_nonneg (z - w)]

end RemovableSingularityLean.OneSidedCurvature
