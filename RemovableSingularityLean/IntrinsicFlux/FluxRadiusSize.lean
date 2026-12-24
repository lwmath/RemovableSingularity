/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRatioBounds
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
public import RemovableSingularityLean.IntrinsicFlux.FluxRadialA
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Tactic.NormNum

/-!
# Uniform coefficients for the corrected radius

§5. Choose the coefficient bounds before
rescaling or choosing the surface. The frame at the point uses any
local defining function and the prescribed tangent direction.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace

local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1

theorem flux_radius_size {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ M : ℝ, 0 < M ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let G := fun y : E3 => F (c + τ • y)
      ∀ {S : Set E3} {x e : E3}, embedded_surface S → x ∈ S → x ∈ K →
        ‖e‖ = 1 → e ∈ tangentConeAt ℝ S x →
        |fluxIntrinsicRatio G S x e| ≤ M ∧ |fluxRadialA G S x e| ≤ M ∧
          ‖fluxIntrinsicTensor G S x e‖ ≤ M := by
  obtain ⟨L,hL,hbnd⟩ := flux_ratio_bounds hl hf hell
  obtain ⟨B,_,hsize,_⟩ := white_coefficient_bounds hf
  refine ⟨max L B,hL.trans_le (le_max_left _ _),?_⟩
  intro c τ h G S x e hs hx hxK he ht
  obtain ⟨_,hh',hf',hell'⟩ := flux_scale_inputs hb hh hf hell h
  have hxU : x ∈ U := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hxK
  obtain ⟨g,hg⟩ := hs x hx
  let n := gapLocalNormal g x
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  rw [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp),SetLike.mem_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_right] at ht
  obtain ⟨hE,hperp⟩ := flux_oriented_frame hn he ht
  have hj : ‖joP G (x,n)‖ ≤ B :=
    (hsize (c + τ • x,n) ⟨(flux_scale_patch h).2.1 hxK,
      mem_closedBall_zero_iff.mpr (hn.le.trans (by norm_num)),hn.ge⟩).1
  obtain ⟨hp,hq⟩ := higher_frame_elliptic
    (hf' x hxU n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))) (hell' x hxU n hn) hj hE hperp
  rw [flux_intrinsic_ratio_eq (F := G) hs hx hg (hh' x hxU),
    flux_radial_a_eq (F := G) hs hx hg (hh' x hxU),
    flux_intrinsic_tensor_eq (F := G) hs hx hg (hh' x hxU)]
  refine ⟨(hbnd c τ h _ (flux_frames_mem hxK hn hE hperp)).2.1.trans (le_max_left _ _),
    le_trans ?_ (le_max_right _ _),le_trans ?_ (le_max_right _ _)⟩
  · obtain ⟨_,_,_,ha,hb',_⟩ := flux_phase_derivatives hl hp hq 0
    simpa [fluxRotD,frameQuadratic] using!
      (abs_of_pos (hl.trans_le ha)).trans_le hb'
  rw [fluxTensor,LinearIsometryEquiv.norm_map]
  exact ((joP G (x,n)).le_of_opNorm_le hj e).trans_eq (by rw [he,mul_one])

end RemovableSingularityLean.IntrinsicFlux
