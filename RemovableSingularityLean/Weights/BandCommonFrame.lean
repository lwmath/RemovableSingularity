/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCentralReturn
public import RemovableSingularityLean.OneSidedCurvature.TubeFrameOrder
public import RemovableSingularityLean.OneSidedCurvature.TubeFrameScale
public import RemovableSingularityLean.OneSidedCurvature.TubeFrameTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The same horizontal frame for all hits of the central normal

§6. Reparametrize each disk by an isometry of the
horizontal plane. Reverse the height for hits below the center.
-/

public section

namespace RemovableSingularityLean.Weights

open Metric Set OneSidedCurvature LocalGeometry RemovalCriteria Filter
open scoped RealInnerProductSpace Topology ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "D" => fderiv ℝ

variable {S : Set E3} {c e : E3} {a : ℝ} {i j : Plane →ₗᵢ[ℝ] E3}

theorem band_common_frame {v : Plane → ℝ} (hs : embedded_surface S)
    (ha : 0 < a) (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    (hv : tubeWallUnit S c e a i v)
    (hd : ∀ z ∈ ball 0 1, ‖D v z‖ ≤ 1/12) :
    ∃ u : Plane → ℝ, tubeWallUnit S c e a j u ∧ u 0 = v 0 ∧
      ∀ z ∈ ball 0 1, ‖D u z‖ ≤ 1/12 := by
  let P := i.toContinuousLinearMap.adjoint.comp j.toContinuousLinearMap
  have hp (z) : i (P z) = j z := by
    obtain ⟨w,hw⟩ := (hi _).mp ((hj _).mpr ⟨z,rfl⟩)
    change i (i.toContinuousLinearMap.adjoint (j z)) = j z
    rw [← hw]
    exact congrArg i (DFunLike.congr_fun i.adjoint_comp_self w)
  have hn (z) : ‖P z‖ = ‖z‖ := by rw [← i.norm_map,hp,j.norm_map]
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun z => by rw [one_mul,hn]
  have hm (z) (hz : z ∈ ball (0:Plane) 1) : P z ∈ ball (0:Plane) 1 :=
    mem_ball_zero_iff.mpr ((hn z).trans_lt (mem_ball_zero_iff.mp hz))
  have hb (z) (hz : z ∈ ball (0:Plane) 1) : ‖D (v ∘ P) z‖ ≤ 1/12 := by
    rw [fderiv_comp z ((hv.1 _ (hm z hz)).differentiableAt (by decide)) P.differentiableAt,
      P.fderiv]
    exact ((D v (P z)).opNorm_comp_le P).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hP).trans (hd _ (hm z hz)))
  refine ⟨v ∘ P,tube_tangent_base hs ha he hj ?_ (fun z hz =>
    (hb z hz).trans (by norm_num)) ?_,by simp,hb⟩
  · intro z hz
    exact (hv.1 _ (hm z hz)).comp z P.contDiff.contDiffAt
  intro z hz
  simpa only [hp,Function.comp_apply] using (hv.2.2 _ (hm z hz)).1

theorem band_common_side {t C K ε : ℝ} (hs : embedded_surface S)
    (ha : 0 < a) (he : ‖e‖ = 1) (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    (ht : tubeFixedHeight S c e a t C K ε ∨ tubeFixedHeight S c (-e) a (-t) C K ε) :
    ∃ u : Plane → ℝ, tubeWallUnit S c e a j u ∧ u 0 = t/a ∧
      ∀ z ∈ ball 0 1, ‖D u z‖ ≤ 1/12 := by
  rcases ht with ht|ht
  · obtain ⟨i,_,v,_,_,hi,_,hv,_,_,hv0,hd,_⟩ := ht
    rw [← hv0]
    exact band_common_frame hs ha he hi hj hv (fun z hz => (hd z hz).2.1)
  obtain ⟨i,_,v,_,_,hi,_,hv,_,_,hv0,hd,_⟩ := ht
  have hi' (w) : ⟪e,w⟫ = 0 ↔ ∃ z, i z = w := by
    simpa only [inner_neg_left,neg_eq_zero] using hi w
  have hd' (z) (hz : z ∈ ball (0:Plane) 1) : ‖D (-v) z‖ ≤ 1/12 := by
    rw [fderiv_neg,norm_neg]
    exact (hd z hz).2.1
  have hu : tubeWallUnit S c e a i (-v) := by
    refine tube_tangent_base hs ha he hi' (fun z hz => (hv.1 z hz).neg)
      (fun z hz => (hd' z hz).trans (by norm_num)) ?_
    intro z hz
    simpa only [Pi.neg_apply,neg_smul,smul_neg] using (hv.2.2 z hz).1
  have h0 : (-v) 0 = t/a := by rw [Pi.neg_apply,hv0,neg_div,neg_neg]
  rw [← h0]
  exact band_common_frame hs ha he hi' hj hu hd'

end RemovableSingularityLean.Weights
