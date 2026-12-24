/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedTarget
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedCoordinates
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Tactic.Abel

/-!
# The normal graph lands on the chosen upper sheet

§6. Relative openness identifies the upper section throughout
the disk. The physical endpoint has horizontal coordinate P, so
injectivity and coverage pass to the actual normal graph.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open RemovalCriteria Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

theorem tube_fixed_landing {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v H : Plane → ℝ} {a : ℝ} (ha : 0 < a) (he : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u) (hv : tubeWallUnit T c e a i v)
    (hu0 : u 0 = 0) (hd0 : fderiv ℝ u 0 = 0) (hH0 : H 0 = v 0) :
    let N := fun x => e - i (gradient u x)
    let s := fun x => H x / ‖N x‖
    let P := fun x => x - s x • gradient u x
    let g := fun x => c + a • (i x + u x • e)
    let f := fun x => c + a • (i x + v x • e)
    let Y := fun x => g x + (a * H x) • normalize (N x)
    P 0 = 0 → InjOn P D → ball 0 (1 / 8) ⊆ P '' D →
    (∀ x ∈ D, P x ∈ ball 0 1 ∧ ContDiffAt ℝ 1 s x ∧ ContDiffAt ℝ 1 P x ∧ Y x ∈ T) →
    InjOn Y D ∧ f '' ball 0 (1 / 8) ⊆ Y '' D ∧
      ∀ x ∈ D, v (P x) = u x + s x ∧ Y x = f (P x) := by
  intro N s P g f Y h0 hinj hcov hp
  let b := fun x => u x + s x
  have heq (x) : Y x = c + a • (i (P x) + b x • e) := by
    have Hs : (a * H x) • normalize (N x) = a • (s x • N x) := by
      rw [NormedSpace.normalize,smul_smul,mul_assoc,← div_eq_mul_inv,mul_smul]
    unfold Y g
    rw [Hs,add_assoc,← smul_add]
    unfold P b N
    rw [map_sub,map_smul,add_smul,smul_sub]
    congr 2
    abel
  have hsub : D ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hc : ContinuousOn P D := fun x hx =>
    (hp x hx).2.2.1.continuousAt.continuousWithinAt
  have hb : ContinuousOn b D := fun x hx =>
    ((hu.1 x (hsub hx)).continuousAt.add (hp x hx).2.1.continuousAt).continuousWithinAt
  have htarget := tube_fixed_target ha he hi hv hc hb
    (fun x hx => ⟨(hp x hx).1,by rw [← heq]; exact (hp x hx).2.2.2⟩)
    (by simp [b,s,N,h0,hH0,hu0,gradient,hd0,he])
  have hy (x) (hx : x ∈ D) : Y x = f (P x) := by rw [heq,htarget x hx]
  refine ⟨?_,?_,fun x hx => ⟨(htarget x hx).symm,hy x hx⟩⟩
  · intro x hx y hy' h
    apply hinj hx hy'
    rw [hy x hx,hy y hy'] at h
    let Q := i.toContinuousLinearMap.adjoint
    have hQ (z) : Q (i z) = z := DFunLike.congr_fun i.adjoint_comp_self z
    have hQe : Q e = 0 := by
      apply i.injective
      rw [white_projection_split he hi,map_zero,real_inner_self_eq_norm_sq,he,
        one_pow,one_smul,sub_self]
    have h' := congrArg Q (smul_right_injective E3 ha.ne' (add_left_cancel h))
    simpa only [map_add,map_smul,hQe,smul_zero,add_zero,hQ] using h'
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,rfl⟩ := hcov hz
  exact ⟨x,hx,hy x hx⟩

end RemovableSingularityLean.OneSidedCurvature
