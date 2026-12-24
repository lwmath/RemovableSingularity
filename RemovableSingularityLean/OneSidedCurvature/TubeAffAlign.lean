/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeMeasurable
public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.OneSidedCurvature.TubeAligned
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Aligning a given normal and its shape for the affine comparison

§4. The operator norm is controlled by the Hilbert–Schmidt
distance. At perpendicular normals, either sign has the same normal
distance and the smaller shape distance selects one of them.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ

theorem tube_norm_le_distance (A T : E3 →L[ℝ] E3) : ‖A - T‖ ≤ tubeDistance A T 1 := by
  let B := A - T
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  calc
    ‖B v‖ = ‖∑ j, (b.repr v j) • B (b j)‖ := by
      simp_rw [← map_smul,← map_sum,b.sum_repr]
    _ ≤ ∑ j, ‖B (b j)‖ * |⟪b j,v⟫| := by
      simpa only [norm_smul,Real.norm_eq_abs,b.repr_apply_apply,mul_comm] using
        norm_sum_le Finset.univ (fun j => (b.repr v j) • B (b j))
    _ ≤ tubeDistance A T 1 * ‖v‖ := by
      simp only [tubeDistance,one_smul]
      simpa only [sq_abs,b.sum_sq_inner_right,Real.sqrt_sq (norm_nonneg v),B,sub_apply] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖B (b j)‖) (fun j => |⟪b j,v⟫|)

theorem tube_aff_align {S : Set E3} {x e : E3} {g w : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (he : ‖e‖ = 1) (hd : DifferentiableAt ℝ (graphHeight e w) x) :
    let n := leafNormal g x
    let A := (D (leafNormal g) x).comp (svProj n)
    let N := leafNormal (graphHeight e w) x
    let T := tubeReference e w x
    let d := tubeDefect S (leafNormal (graphHeight e w)) (tubeReference e w) x
    (0 ≤ ⟪n,N⟫ ∧ ‖n - N‖ ≤ 2 * tubeTilt S e w x ∧ ‖A - T‖ ≤ d) ∨
      (0 ≤ ⟪-n,N⟫ ∧ ‖-n - N‖ ≤ 2 * tubeTilt S e w x ∧ ‖-A - T‖ ≤ d) := by
  intro n A N T d
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hu : euclideanUnitNormal S x n :=
    ⟨hn,g,⟨hg.1.of_le (by decide),hg.2⟩,fun v => (ho v).mp⟩
  obtain ⟨m,hm,_,_,hclose⟩ := tube_aligned_normal hs hx hu he hd
  have hnear (z : E3) (hz : m = z ∨ m = -z) (ha : 0 ≤ ⟪z,N⟫) :
      ‖z - N‖ ≤ 2 * tubeTilt S e w x := by
    refine le_trans ?_ hclose
    change ‖z - N‖ ≤ ‖m - N‖
    rcases hz with h|h
    · rw [h]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [h,norm_sub_sq_real,norm_sub_sq_real,norm_neg,inner_neg_left]
    linarith only [ha]
  have hdef : d = tubeChoice ⟪n,N⟫ (tubeDistance A T 1) (tubeDistance A T (-1)) :=
    tube_defect_local hs hx hg
  have hbound (B : E3 →L[ℝ] E3) (hb : d = tubeDistance B T 1) : ‖B - T‖ ≤ d := by
    rw [hb]
    exact tube_norm_le_distance B T
  rcases tube_choice_cases ⟪n,N⟫ (tubeDistance A T 1) (tubeDistance A T (-1)) with h|h
  · exact Or.inl ⟨h.1,hnear n hm h.1,hbound A (hdef.trans h.2)⟩
  have ha : 0 ≤ ⟪-n,N⟫ := by
    rw [inner_neg_left,neg_nonneg]
    exact h.1
  have hm' : m = -n ∨ m = - -n := by rwa [neg_neg,or_comm]
  refine Or.inr ⟨ha,hnear (-n) hm' ha,hbound (-A) ?_⟩
  rw [hdef,h.2]
  unfold tubeDistance
  simp only [neg_apply,neg_smul,sub_neg_eq_add,neg_sub_left,norm_neg,add_comm]

end RemovableSingularityLean.OneSidedCurvature
