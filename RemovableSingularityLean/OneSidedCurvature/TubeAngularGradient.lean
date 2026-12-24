/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Tangential gradients of the tilt and of angular components

§4. The tilt agrees locally on the surface with the length
of the projection of a local normal onto the reference tangent plane.
At positive tilt the gradient of this length is the tangential part of
the adjoint derivative applied to the unit projection direction.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ

variable {S : Set E3} {x e : E3} {g w : E3 → ℝ}

private theorem tube_projection_swap {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖b - ⟪a,b⟫ • a‖ = ‖a - ⟪b,a⟫ • b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real, norm_smul, ha, hb, real_inner_smul_right,
    real_inner_comm a b]

private theorem tube_angular_adjoint {v : E3 → E3} {φ : E3 → ℝ} {a : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (hd : DifferentiableAt ℝ φ x) (hu : ∀ z, D φ x z = ⟪a,D v x z⟫) :
    gapBaseGradient S φ x = svProj (leafNormal g x) ((D v x).adjoint a) := by
  have he : gradient φ x = (D v x).adjoint a := by
    apply ext_inner_right ℝ
    intro z
    rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, hu]
  rw [higher_gradient_local hs hx hg hd, he]
  rfl

private theorem tube_angular_norm {v : E3 → E3} (hv : DifferentiableAt ℝ v x)
    (hp : 0 < ‖v x‖) (z : E3) :
    D (fun y => ‖v y‖) x z = ⟪‖v x‖⁻¹ • v x,D v x z⟫ := by
  have hd := (hv.norm ℝ (norm_pos_iff.mp hp)).hasFDerivAt
  have hsq := hv.hasFDerivAt.norm_sq
  simp only [sq] at hsq
  have h := DFunLike.congr_fun ((hd.fun_mul hd).unique hsq) z
  rw [real_inner_smul_left]
  apply mul_left_cancel₀ hp.ne'
  rw [mul_inv_cancel_left₀ hp.ne']
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  simpa only [add_apply, smul_apply, smul_eq_mul, two_smul, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, two_mul] using h

/-- On a defining chart the projected normal realizes the tilt. The
adjoint of its derivative gives the tilt gradient away from zero and
the gradients of all fixed components everywhere on the chart. -/
theorem tube_angular_gradient (hs : embedded_surface S) (hx : x ∈ S)
    (hg : defines_surface_at 2 g S x) (he : ‖e‖ = 1)
    (hw : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) :
    let N := leafNormal (graphHeight e w)
    let m := leafNormal g
    let v := fun y => svProj (N y) (m y)
    (tubeTilt S e w =ᶠ[𝓝[S] x] fun y => ‖v y‖) ∧ DifferentiableAt ℝ v x ∧
    (0 < tubeTilt S e w x → gapBaseGradient S (tubeTilt S e w) x =
      svProj (m x) ((D v x).adjoint (‖v x‖⁻¹ • v x))) ∧
    ∀ t : E3, gapBaseGradient S (fun y => ⟪t,v y⟫) x =
      svProj (m x) ((D v x).adjoint t) := by
  intro N m v
  have hc : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (graphHeight e w) y := by
    filter_upwards [hw] with y hy
    let L := innerSL ℝ e
    let P : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - L.smulRight e
    change ContDiffAt ℝ 2 w (P y) at hy
    exact L.contDiff.contDiffAt.sub (hy.comp y P.contDiff.contDiffAt)
  have hl := gap_local_normal_eventually hg
  have hrep : tubeTilt S e w =ᶠ[𝓝[S] x] fun y => ‖v y‖ := by
    filter_upwards [self_mem_nhdsWithin, hc.filter_mono nhdsWithin_le_nhds,
      hl.filter_mono nhdsWithin_le_nhds] with y hy hh hmy
    obtain ⟨_, hm, hg', ho⟩ := hmy
    have hd := hh.differentiableAt (by decide)
    have hN : ‖N y‖ = 1 := (graph_height_reference_normal he hd).2.2.2.1
    exact (tubeTilt_eq_normal hs hy hg' hm (fun z => (ho z).mp) hd).1.trans
      (tube_projection_swap hm hN)
  have hh := hc.self_of_nhds.differentiableAt (by decide)
  have hr := abs_real_inner_le_norm (gradient (graphHeight e w) x) e
  rw [inner_gradient_left, leaf_axial_derivative (graphHeight_translate he w) hh, abs_one,
    he, mul_one] at hr
  have hn : DifferentiableAt ℝ N x := (tube_shape_norm hc.self_of_nhds hr).1
  have hm : DifferentiableAt ℝ m x := hl.self_of_nhds.1.differentiableAt one_ne_zero
  have hv : DifferentiableAt ℝ v x := hm.sub ((hn.inner ℝ hm).smul hn)
  refine ⟨hrep,hv,?_,?_⟩
  · intro hp
    have hp' : 0 < ‖v x‖ := (hrep.eq_of_nhdsWithin hx) ▸ hp
    have hrel : gapBaseGradient S (tubeTilt S e w) x =
        gapBaseGradient S (fun y => ‖v y‖) x := by
      simp only [gapBaseGradient, gapTangentialGradient, gradientWithin,
        hrep.fderivWithin_eq_of_mem hx]
    rw [hrel]
    exact tube_angular_adjoint hs hx hg (hv.norm ℝ (norm_pos_iff.mp hp'))
      (tube_angular_norm hv hp')
  · intro t
    have ht : DifferentiableAt ℝ (fun _ : E3 => t) x := differentiableAt_const t
    apply tube_angular_adjoint hs hx hg (ht.inner ℝ hv)
    intro z
    rw [fderiv_inner_apply ℝ ht hv, fderiv_const_apply, zero_apply, inner_zero_left, add_zero]

end RemovableSingularityLean.OneSidedCurvature
