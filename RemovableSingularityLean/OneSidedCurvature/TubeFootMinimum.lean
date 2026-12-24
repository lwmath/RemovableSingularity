/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalDirection
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalLifts
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Normal direction at a nearest graph point

§6. The first variation of squared distance puts the
center on the normal line through an interior minimum. Positive
separation at the origin rules out a step of length zero.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric InnerProductSpace LocalGeometry NormedSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_foot_minimum {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} {a : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hv : tubeWallUnit T c e a i v) (hv0 : 0 < v 0)
    {x : Plane} (hx : x ∈ ball 0 1)
    (hm : IsLocalMin (fun z => ‖z‖ ^ 2 + v z ^ 2) x) :
    let p := c + a • (i x + v x • e)
    tubeNormalStep T ‖p - c‖ p c := by
  intro p
  have hd := ((hv.1 x hx).differentiableAt (by decide)).hasFDerivAt
  have hz := hm.hasFDerivAt_eq_zero
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.fun_add (hd.pow 2))
  have hgrad : x = (-v x) • gradient v x := by
    apply ext_inner_right ℝ
    intro w
    rw [real_inner_smul_left,inner_gradient_left]
    have H := DFunLike.congr_fun hz w
    simp only [two_smul,add_apply,smul_apply,zero_apply,innerSL_apply_apply,smul_eq_mul,
      show 2 - 1 = (1 : ℕ) from rfl,pow_one] at H
    linarith only [H]
  have hvx : v x ≠ 0 := by
    intro h
    have hx0 : x = 0 := by simpa only [h,neg_zero,zero_smul] using hgrad
    exact hv0.ne' (hx0 ▸ h)
  let N := e - i (gradient v x)
  obtain ⟨hn,_,hdir⟩ := tube_normal_direction hT ha he hi hv hx
  have hline : c - p = (-(a * v x)) • N := by
    have hix := congrArg i hgrad
    rw [map_smul,neg_smul] at hix
    rw [← neg_sub p c,neg_smul]
    unfold p N
    rw [add_sub_cancel_left,hix,mul_smul,smul_sub,sub_eq_neg_add]
  have hk : -(a * v x) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha.ne' hvx)
  have hpos : 0 < ‖c - p‖ := by
    rw [hline,norm_smul]
    exact mul_pos (norm_pos_iff.mpr hk) (zero_lt_one.trans_le hn)
  refine ⟨normalize (c - p),?_,‖c - p‖,⟨hpos,(norm_sub_rev _ _).le⟩,?_⟩
  · rw [hline]
    rcases hk.lt_or_gt with h|h
    · rw [normalize_smul_of_neg h]
      exact hdir.elim (fun h => Or.inr (congrArg Neg.neg h))
        (fun h => Or.inl ((congrArg Neg.neg h).trans (neg_neg _)))
    rw [normalize_smul_of_pos h]
    exact hdir
  rw [norm_smul_normalize,add_sub_cancel]

end RemovableSingularityLean.OneSidedCurvature
