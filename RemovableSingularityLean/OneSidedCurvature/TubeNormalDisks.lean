/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalPatch
public import RemovableSingularityLean.OneSidedCurvature.TubeBandCore
import RemovableSingularityLean.OneSidedCurvature.TubeNormalDirection
import RemovableSingularityLean.OneSidedCurvature.TubeNormalCover
import Mathlib.Tactic.Linarith

/-!
# Two intrinsic disks in the normal correspondence

§6. Both centers correspond to parameter zero.
The upper image covers an intrinsic disk even though its parameter
is the foot on the base. The displacement can be used again with
either sign of the selected unit normal at the next base point.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set InnerProductSpace LocalGeometry NormedSpace
open scoped RealInnerProductSpace ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

theorem tube_normal_disks {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v : Plane → ℝ} {a ε K : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u)
    (hv : tubeWallUnit T c e a i v) (hu0 : u 0 = 0) (hd0 : fderiv ℝ u 0 = 0)
    (hε : ε ∈ Ioc (0:ℝ) (1 / 1572))
    (hgap : ∀ x ∈ ball 0 1, a * (v x - u x) ≤ K)
    (hp : tubeNormalPatch T c e a i u v ε) :
    let g := fun x => c + a • (i x + u x • e)
    let y := c + a • (i 0 + v 0 • e)
    ∃ h : Plane → E3, g 0 = c ∧ h 0 = y ∧
      (∀ z, intrinsicEDist T c z < ENNReal.ofReal (a / 8) → z ∈ g '' D) ∧
      (∀ z, intrinsicEDist T y z < ENNReal.ofReal (a / 8) → z ∈ h '' D) ∧
      (∀ x ∈ D, g x ∈ T ∧ h x ∈ T ∧
        ∃ n : E3, (n = gapBaseNormal T (g x) (g x) ∨ n = -gapBaseNormal T (g x) (g x)) ∧
          ∃ s ∈ Ioc (0:ℝ) (6 * K), h x = g x + s • n) ∧
      ∀ x ∈ D, ∀ z ∈ D, |dist (h x) (h z) - dist (g x) (g z)| ≤ 786 * ε * dist (g x) (g z) := by
  intro g y
  obtain ⟨t,ht,hl⟩ := hp
  let w := fun x => t x • gradient u x
  let H := fun x => c + a • (i x + v x • e)
  let h := fun x => H (x - w x)
  have hw : w 0 = 0 := by simp [w,gradient,hd0]
  have hw' (x) (hx : x ∈ D) (z) (hz : z ∈ D) : ‖w x - w z‖ ≤ 1 / 2 * ‖x - z‖ :=
    (hl x hx z hz).2.1.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hε.2]) (norm_nonneg _))
  have hcov := (tube_normal_cover hw hw').2
  have hg : g 0 = c := by simp [g,hu0]
  have hh : h 0 = y := by unfold h; rw [hw,sub_zero]
  have hsub : D ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  refine ⟨h,hg,hh,?_,?_,?_,fun x hx z hz => (hl x hx z hz).2.2⟩
  · intro z hz
    rw [← hg,← mul_one_div] at hz
    obtain ⟨x,hx,hxz⟩ := tube_band_core ha (by norm_num : (0:ℝ) < 1 / 8)
      (by norm_num) he hi hu z hz
    exact ⟨x,ball_subset_ball (by norm_num) hx,hxz⟩
  · intro z hz
    rw [← mul_one_div] at hz
    obtain ⟨x,hx,hxz⟩ := tube_band_core ha (by norm_num : (0:ℝ) < 1 / 8)
      (by norm_num) he hi hv z hz
    obtain ⟨p,hp',hpx⟩ := hcov hx
    exact ⟨p,hp',(congrArg H hpx).trans hxz⟩
  intro x hx
  obtain ⟨htx,_,_,_,hm,heq,_⟩ := ht x hx
  let N := e - i (gradient u x)
  obtain ⟨h₁,h₃,hn⟩ := tube_normal_direction hT ha he hi hu (hsub hx)
  have hpos := mul_pos ha htx.1
  refine ⟨(hu.2.2 _ (hsub hx)).1,hm,NormedSpace.normalize N,hn,a * t x * ‖N‖,
    ⟨mul_pos hpos (zero_lt_one.trans_le h₁),?_⟩,?_⟩
  · have hb := mul_le_mul_of_nonneg_left htx.2 ha.le
    have hc := mul_le_mul_of_nonneg_left h₃ hpos.le
    change a * t x * ‖e - i (gradient u x)‖ ≤ _
    linarith only [hb,hc,hgap _ (hsub hx)]
  · rw [mul_smul (a * t x),norm_smul_normalize]
    exact heq

end RemovableSingularityLean.OneSidedCurvature
