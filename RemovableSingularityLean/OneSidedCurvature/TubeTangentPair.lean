/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeTangentBase
import Mathlib.Analysis.Calculus.FDeriv.Comp
import RemovableSingularityLean.RemovalCriteria.WhiteLift

/-!
# The common coordinates of a neighboring pair

§6. Read back the reference profile from the tangent graph.
Its value and derivative at the center vanish. Both profiles are
measured in the same physical length unit.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_tangent_pair {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v : Plane → ℝ} {d ρ s : ℝ} (hT : embedded_surface T) (hd : 0 < d) (hρ : 0 < ρ)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (h0 : u 0 = 0) (hd0 : fderiv ℝ u 0 = 0) :
    let S₀ := (fun z => i z + u z • e) '' ball 0 s
    (fun z => c + ρ • z) '' S₀ ⊆ T → tubeWallUnit S₀ 0 e d i v →
    tubeWallUnit T c e (ρ * d) i v ∧ v 0 = 0 ∧ fderiv ℝ v 0 = 0 := by
  intro S₀ href hv
  have H (y) (hy : y ∈ ball 0 1) : d • (i y + v y • e) ∈ S₀ := by
    simpa only [zero_add] using (hv.2.2 y hy).1
  have hP : tubeWallUnit T c e (ρ * d) i v := by
    apply tube_tangent_base hT (mul_pos hρ hd) he hi hv.1 hv.2.1
    intro y hy
    rw [mul_smul]
    exact href (mem_image_of_mem _ (H y hy))
  let P := i.toContinuousLinearMap.adjoint
  have hPi (z) : P (i z) = z := DFunLike.congr_fun i.adjoint_comp_self z
  have hPe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,map_zero,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self]
  have hv' : v =ᶠ[𝓝 0] d⁻¹ • (fun z => u (d • z)) := by
    filter_upwards [ball_mem_nhds (0 : Plane) zero_lt_one] with y hy
    obtain ⟨z,_,hz⟩ := H y hy
    have hz' := congrArg P hz
    simp only [map_add,map_smul,hPe,smul_zero,add_zero,hPi] at hz'
    have hh := congrArg (fun x => ⟪e,x⟫) hz
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,
      one_pow,mul_one,(hi _).mpr ⟨z,rfl⟩,(hi _).mpr ⟨y,rfl⟩,zero_add] at hh
    rw [hz'] at hh
    rw [Pi.smul_apply,hh,smul_eq_mul,inv_mul_cancel_left₀ hd.ne']
  refine ⟨hP,?_,?_⟩
  · rw [hv'.self_of_nhds,Pi.smul_apply,smul_zero,h0,smul_zero]
  · rw [hv'.fderiv_eq,fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,
      smul_zero,hd0,smul_zero,smul_zero]

end RemovableSingularityLean.OneSidedCurvature
