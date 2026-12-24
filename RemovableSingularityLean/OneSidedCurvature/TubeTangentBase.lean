/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSideOpen
public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The reference profile as a graph on the full physical surface

§6. Use the same coordinates and radius as for the other
profile. The zero set in the open cylinder is precisely the image
of the profile, so relative openness follows by vertical retraction.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_tangent_base {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} {t : ℝ} (hT : embedded_surface T) (ht : 0 < t)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hv : ∀ y ∈ ball 0 1, ContDiffAt ℝ 2 v y) (hd : ∀ y ∈ ball 0 1, ‖fderiv ℝ v y‖ ≤ 2)
    (hm : ∀ y ∈ ball 0 1, c + t • (i y + v y • e) ∈ T) :
    tubeWallUnit T c e t i v := by
  let P := i.toContinuousLinearMap.adjoint
  have hPi (z) : P (i z) = z := DFunLike.congr_fun i.adjoint_comp_self z
  have hPe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,map_zero,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self]
  let Q := fun x => t⁻¹ • P (x - c)
  let h := fun x => ⟪e,x - c⟫ - t * v (Q x)
  let g := fun y => c + t • (i y + v y • e)
  let U := Q ⁻¹' ball 0 1
  have hQ : Differentiable ℝ Q := by unfold Q; fun_prop
  have ho : IsOpen U := isOpen_ball.preimage hQ.continuous
  have ht' (x : E3) (a : ℝ) : h (x + a • e) = h x + a := by
    have H : x + a • e - c = (x - c) + a • e := by abel
    simp only [h,Q,H,map_add,map_smul,hPe,smul_zero,add_zero,inner_add_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
    ring
  have hzero (y) : Q (g y) = y ∧ h (g y) = 0 := by
    have H : Q (g y) = y := by
      simp only [Q,g,add_sub_cancel_left,map_smul,map_add,hPe,smul_zero,add_zero,
        hPi,inv_smul_smul₀ ht.ne']
    refine ⟨H,?_⟩
    unfold h
    rw [H]
    simp only [g,add_sub_cancel_left,real_inner_smul_right,inner_add_right,
      (hi _).mpr ⟨y,rfl⟩,real_inner_self_eq_norm_sq,he,one_pow,mul_one,zero_add,sub_self]
  have hset : {x ∈ U | h x = 0} = g '' ball 0 1 := by
    ext x
    constructor
    · rintro ⟨hx,hz⟩
      refine ⟨Q x,hx,?_⟩
      have hh := sub_eq_zero.mp hz
      unfold g Q
      rw [smul_add,map_smul,smul_inv_smul₀ ht.ne',← mul_smul,
        show i (P (x - c)) = _ from white_projection_split he hi (x - c)]
      change c + ((x - c - ⟪e,x - c⟫ • e) + (t * v (Q x)) • e) = x
      rw [← hh,sub_add_cancel,add_sub_cancel]
    · rintro ⟨y,hy,rfl⟩
      exact ⟨show Q (g y) ∈ ball 0 1 by rwa [(hzero y).1],(hzero y).2⟩
  have hsub : {x ∈ U | h x = 0} ⊆ T := by
    rw [hset]
    exact image_subset_iff.mpr hm
  refine ⟨hv,hd,?_⟩
  intro y hy
  refine ⟨hm y hy,?_⟩
  have hgy : g y ∈ U := show Q (g y) ∈ ball 0 1 by rwa [(hzero y).1]
  have hv' : DifferentiableAt ℝ v (Q (g y)) := (hv _ hgy).differentiableAt (by decide)
  change g '' ball 0 1 ∈ 𝓝[T] (g y)
  rw [← hset]
  apply tube_side_open hT ho he ht' hsub hgy (hzero y).2
  exact ((innerSL ℝ e).differentiableAt.comp _ (differentiableAt_id.sub_const c)).sub
    ((hv'.comp _ (hQ _)).const_mul t)

end RemovableSingularityLean.OneSidedCurvature
