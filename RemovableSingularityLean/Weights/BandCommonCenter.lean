/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCommonFrame
public import RemovableSingularityLean.Weights.BandFinite
public import RemovableSingularityLean.OneSidedCurvature.TubeFrameOrder
public import RemovableSingularityLean.OneSidedCurvature.TubeFrameScale
public import RemovableSingularityLean.OneSidedCurvature.TubeFrameTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Include the tangent disk in the ordered family

§6. The central label is present even if there are no
other sheets. Keep a bound on its slope linear in the distance from zero.
-/

public section

namespace RemovableSingularityLean.Weights

open Metric Set OneSidedCurvature LocalGeometry RemovalCriteria Filter
open scoped RealInnerProductSpace Topology ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "D" => fderiv ℝ

variable {S : Set E3} {c e : E3} {a : ℝ} {i j : Plane →ₗᵢ[ℝ] E3}

theorem band_common_center (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : c ∈ S) (hr : 0 < ‖c‖)
    (hb : closedBall c (cappedRadius S (‖c‖/100) c) ⊆ P₀)
    (hle : cappedRadius S (‖c‖/100) c ≤ 1) :
    let a := cappedRadius S (‖c‖/100) c / 16384
    let e := gapBaseNormal S c c
    ∃ (j : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) ∧ tubeWallUnit S c e a j u ∧
      u 0 = 0 ∧ D u 0 = 0 ∧
      ∀ z ∈ ball 0 1, ‖D u z‖ ≤ 1/12 ∧ ‖D u z‖ ≤ 54 * ‖z‖ := by
  intro a e
  let s := cappedRadius S (‖c‖/100) c
  let d : ℝ := 1/16384
  have hd : 0 < d := by norm_num [d]
  have hR : 0 < ‖c‖/100 := by positivity
  have hpos : 0 < s := cappedRadius_pos hs hR hc
  obtain ⟨he,j,f,hj,hf0,hdf,hf⟩ :=
    tube_frame_tangent hs hp hc hR ⟨hpos,hle⟩ le_rfl hb (Or.inl rfl)
  have hsub : ball (0:Plane) d ⊆ ball 0 (1/2048) := ball_subset_ball (by norm_num [d])
  obtain ⟨hu,hdu⟩ := tube_frame_scale (u := f) (c := c) (t := 0)
    hs hpos hd he hj (by norm_num : (1:ℝ) / 32 ≤ 2)
    (fun z hz => (hf z (hsub hz)).1) (fun z hz => (hf z (hsub hz)).2.1)
    (fun z hz => by simpa only [zero_smul,add_zero] using (hf z (hsub hz)).2.2.2)
  rw [show a = s*d by unfold a s d;ring]
  refine ⟨j,_,hj,hu,by simp [hf0],(hdu 0 (mem_ball_self zero_lt_one)).1.trans
    (by rw [smul_zero,hdf]),?_⟩
  intro z hz
  refine ⟨(hdu _ hz).2.trans (by norm_num),?_⟩
  rw [(hdu _ hz).1]
  have hz' : d • z ∈ ball (0:Plane) d := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_lt_of_lt_one_right hd (mem_ball_zero_iff.mp hz)
  have h := (convex_ball (0:Plane) (1/2048)).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => ((hf x hx).1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    (fun x hx => (hf x hx).2.2.1) (mem_ball_self (by norm_num)) (hsub hz')
  rw [hdf,sub_zero,sub_zero,norm_smul,Real.norm_of_nonneg hd.le] at h
  unfold d at h
  linarith only [h,norm_nonneg z]

end RemovableSingularityLean.Weights
