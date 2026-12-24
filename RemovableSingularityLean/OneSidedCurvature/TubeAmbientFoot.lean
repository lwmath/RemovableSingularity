/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAmbientMinimum
public import RemovableSingularityLean.OneSidedCurvature.TubeAmbientDisk
import RemovableSingularityLean.OneSidedCurvature.TubeFootDistance
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An ambient neighbor and its foot on the reference disk

§6. A nearest point on a compact subdisk lies in its interior
by comparison with the center. This also covers a neighbor on the
reference graph, when the normal step is zero.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open RemovalCriteria Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_ambient_foot {T Ω : Set E3} {c y : E3} {R : ℝ}
    (hT : embedded_surface T) (hp : proper_in T Ω) (hc : c ∈ T) (hR : 0 < R) :
    let σ := cappedRadius T R c
    closedBall c σ ⊆ Ω → ‖y - c‖ ≤ σ / 20480 →
    ∃ p ∈ T, ‖p - y‖ ≤ ‖y - c‖ ∧ ‖p - c‖ ≤ 2 * ‖y - c‖ ∧
      intrinsicEDist T c p ≤ ENNReal.ofReal (6 * ‖y - c‖) ∧
      (p = y ∨ tubeNormalStep T ‖p - y‖ p y) := by
  intro σ hΩ hnear
  obtain ⟨e,i,u,he,hi,hu,hu0⟩ := tube_ambient_disk hT hp hc hR hΩ
  let a := σ / 2048
  have hσ : 0 < σ := cappedRadius_pos hT hR hc
  have ha : 0 < a := by unfold a; positivity
  let g := fun z => c + a • (i z + u z • e)
  let D := closedBall (0:Plane) (1 / 2)
  have hsub : D ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hzero : (0:Plane) ∈ D := mem_closedBall_self (by norm_num)
  have hg : g 0 = c := by simp [g,hu0]
  have hcont : ContinuousOn g D := by
    intro z hz
    exact ((continuousAt_const (y := c)).add ((continuousAt_const (y := a)).smul
      (i.continuous.continuousAt.add ((hu.1 z (hsub hz)).continuousAt.smul
        (continuousAt_const (y := e)))))).continuousWithinAt
  let f := fun z => ‖g z - y‖ ^ 2
  have hf : ContinuousOn f D := (hcont.sub continuousOn_const).norm.pow 2
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall (0:Plane) (1 / 2)).exists_isMinOn
    ⟨0,hzero⟩ hf
  have hxy : ‖g x - y‖ ≤ ‖y - c‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa only [f,hg,norm_sub_rev c y] using (show f x ≤ f 0 from hmin hzero)
  have hxc := (norm_sub_le_norm_sub_add_norm_sub (g x) y c).trans
    ((add_le_add_left hxy _).trans (two_mul ‖y - c‖).symm.le)
  have hlen : a * ‖x‖ ≤ 2 * ‖y - c‖ := by
    refine le_trans ?_ hxc
    unfold g
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,i.norm_map,real_inner_smul_right,real_inner_comm e,(hi _).mpr ⟨x,rfl⟩]
    linarith only [sq_nonneg ‖u x • e‖]
  have hx' : x ∈ ball (0:Plane) (1 / 2) := by
    rw [mem_ball_zero_iff,← mul_lt_mul_iff_right₀ ha]
    unfold a at hlen ⊢
    linarith only [hlen,hnear,hσ]
  have hm : IsLocalMin f x := hmin.isLocalMin (closedBall_mem_nhds_of_mem hx')
  refine ⟨g x,(hu.2.2 x (hsub hx)).1,hxy,hxc,?_,
    tube_ambient_minimum (y := y) hT ha he hi hu (hsub hx) hm⟩
  have H := tube_foot_distance ha he hu (hsub hx)
  change intrinsicEDist T (g 0) (g x) ≤ _ at H
  rw [hg] at H
  exact H.trans (ENNReal.ofReal_le_ofReal (by linarith only [hlen]))

end RemovableSingularityLean.OneSidedCurvature
