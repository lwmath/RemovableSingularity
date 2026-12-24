/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFootMinimum
public import RemovableSingularityLean.OneSidedCurvature.TubeFootDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A nearby normal foot on the second sheet

§6. Minimize the squared distance to the initial center
on a compact subdisk of the upper graph. The center competitor
puts the minimum in the interior and bounds the intrinsic travel
from the given upper point. No uniqueness of this foot is needed.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set InnerProductSpace LocalGeometry NormedSpace
open scoped RealInnerProductSpace ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_foot {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} {a : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hv : tubeWallUnit T c e a i v)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ a / 4)
    (h0 : c + a • (i 0 + v 0 • e) = c + t • e) :
    ∃ p ∈ T, tubeNormalStep T t p c ∧
      intrinsicEDist T (c + t • e) p ≤ ENNReal.ofReal (3 * t) := by
  let f := fun z : Plane => ‖z‖ ^ 2 + v z ^ 2
  let D := closedBall (0:Plane) (1 / 2)
  have hsub : D ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hzero : (0:Plane) ∈ D := mem_closedBall_self (by norm_num)
  have heq : a * v 0 = t := by
    have H := congrArg (fun z => ⟪e,z⟫) (add_left_cancel h0)
    simpa only [real_inner_smul_right,map_zero,zero_add,real_inner_self_eq_norm_sq,
      he,one_pow,mul_one] using H
  have hv0 : 0 < v 0 := pos_of_mul_pos_right (heq.symm ▸ ht) ha.le
  have hsmall : v 0 ≤ 1 / 4 := (mul_le_mul_iff_right₀ ha).mp (by rwa [heq,mul_one_div])
  have hc : ContinuousOn f D := by
    have hu : ContinuousOn v D := fun z hz => (hv.1 z (hsub hz)).continuousAt.continuousWithinAt
    exact (continuous_norm.continuousOn.pow 2).add (hu.pow 2)
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall (0:Plane) (1 / 2)).exists_isMinOn
    ⟨0,hzero⟩ hc
  have hb : ‖x‖ ^ 2 + v x ^ 2 ≤ v 0 ^ 2 := by
    simpa [f] using (show f x ≤ f 0 from hmin hzero)
  have hxv : ‖x‖ ≤ v 0 := le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans hb) hv0.le
  have hi' : x ∈ ball (0:Plane) (1 / 2) :=
    mem_ball_zero_iff.mpr ((hxv.trans hsmall).trans_lt (by norm_num))
  have hm : IsLocalMin f x := hmin.isLocalMin (closedBall_mem_nhds_of_mem hi')
  let p := c + a • (i x + v x • e)
  have hdist : ‖p - c‖ ≤ t := by
    unfold p
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le,← heq]
    apply mul_le_mul_of_nonneg_left _ ha.le
    apply le_of_sq_le_sq _ hv0.le
    rw [norm_add_sq_real,i.norm_map,real_inner_smul_right,real_inner_comm e,
      (hi _).mpr ⟨x,rfl⟩,norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs]
    linarith only [hb]
  obtain ⟨n,hn,s,hs,hp⟩ := tube_foot_minimum hT ha he hi hv hv0 (hsub hx) hm
  refine ⟨p,(hv.2.2 _ (hsub hx)).1,⟨n,hn,s,⟨hs.1,hs.2.trans hdist⟩,hp⟩,?_⟩
  have hlen := tube_foot_distance ha he hv (hsub hx)
  rw [← h0]
  exact hlen.trans (ENNReal.ofReal_le_ofReal (by
    linarith only [mul_le_mul_of_nonneg_left hxv ha.le,heq]))

end RemovableSingularityLean.OneSidedCurvature
