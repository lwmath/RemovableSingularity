/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalDirection
public import RemovableSingularityLean.OneSidedCurvature.TubeWallDifference
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tilt of the upper graph at the center

§6. The lower graph has zero slope at the origin.
Normalizing the upper graph normal costs at most another copy of
the slope difference.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric LocalGeometry NormedSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_frame_tilt {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v : Plane → ℝ} {a : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u) (hv : tubeWallUnit T c e a i v)
    (hd0 : fderiv ℝ u 0 = 0) (hs : tubeWallSmall (v - u) (1 / 2) (1 / 2) (1 / 64)) :
    let y := c + a • (i 0 + v 0 • e)
    ∃ m : E3, (m = gapBaseNormal T y y ∨ m = -gapBaseNormal T y y) ∧ ‖m - e‖ ≤ 1 / 32 := by
  intro y
  have hz : (0 : Plane) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hd := (hs.1 0 (mem_ball_self (by norm_num))).2.1
  rw [fderiv_sub ((hv.1 0 hz).differentiableAt (by decide))
    ((hu.1 0 hz).differentiableAt (by decide)),hd0,sub_zero] at hd
  let N := e - i (gradient v 0)
  obtain ⟨hl,_,hdir⟩ := tube_normal_direction hT ha he hi hv hz
  have hn : N ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hl)
  have hne : ‖N - e‖ ≤ 1 / 64 := by
    rw [norm_sub_rev,show N = e - i (gradient v 0) from rfl,sub_sub_cancel,
      i.norm_map,gradient,LinearIsometryEquiv.norm_map]
    exact hd
  have hnorm : ‖normalize N - N‖ ≤ ‖N - e‖ := by
    rw [norm_sub_rev]
    calc
      _ = ‖(‖N‖ - 1) • normalize N‖ := by rw [sub_smul,one_smul,norm_smul_normalize]
      _ = |‖N‖ - ‖e‖| := by rw [norm_smul,norm_normalize hn,mul_one,Real.norm_eq_abs,he]
      _ ≤ _ := abs_norm_sub_norm_le N e
  refine ⟨normalize N,hdir,(norm_sub_le_norm_sub_add_norm_sub _ N _).trans ?_⟩
  linarith only [hnorm,hne]

end RemovableSingularityLean.OneSidedCurvature
