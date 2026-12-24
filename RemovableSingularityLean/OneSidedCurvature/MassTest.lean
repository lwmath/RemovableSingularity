/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassCell
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The derivative of the surface test along a unit speed ray

§4. Work with the relative C¹ function on the
surface. The velocity annihilates the local defining equation so the
normal part of the relative differential does not contribute.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry
open scoped RealInnerProductSpace ContDiff

variable {S : Set E3} {γ : ℝ → E3} {w : E3 → ℝ} {r : ℝ}

theorem mass_test_deriv (hs : embedded_surface S)
    (hγ : ContDiffAt ℝ 1 γ r) (hS : ∀ᶠ u in 𝓝 r, γ u ∈ S)
    (hv : ‖deriv γ r‖ = 1) (hw : ContDiffWithinAt ℝ 1 w S (γ r)) :
    ContinuousAt (deriv (w ∘ γ)) r ∧
      HasDerivAt (w ∘ γ) (deriv (w ∘ γ) r) r ∧
      |deriv (w ∘ γ) r| ≤ ‖gapBaseGradient S w (γ r)‖ := by
  have hh : ContDiffAt ℝ 1 (w ∘ γ) r :=
    hw.comp_of_preimage_mem_nhdsWithin r hγ (by rw [nhdsWithin_univ]; exact hS)
  refine ⟨?_,(hh.differentiableAt one_ne_zero).hasDerivAt,?_⟩
  · exact (hh.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hγ' := (hγ.differentiableAt one_ne_zero).hasDerivAt
  have he := (hw.differentiableWithinAt one_ne_zero).hasFDerivWithinAt.comp_hasDerivAt r hγ' hS
  have hx := hs (γ r) hS.self_of_nhds
  let f := hx.choose
  have hf : defines_surface_at 2 f S (γ r) := hx.choose_spec
  have hfc : ContDiffAt ℝ 2 f (γ r) := contMDiffAt_iff_contDiffAt.mp hf.1
  have hz : (f ∘ γ) =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [hS,hγ.continuousAt.eventually hf.2.2] with u hu heq
    exact heq.mp hu
  have hzero : fderiv ℝ f (γ r) (deriv γ r) = 0 :=
    ((hfc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hγ').unique
      ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hz)
  have hn := ((gap_local_normal_eventually hf).self_of_nhds.2.2.2 _).mp hzero
  have hn' : ⟪NormedSpace.normalize (gapBaseNormal S (γ r) (γ r)),deriv γ r⟫ = 0 := by
    rw [gapBaseNormal,dite_eq_left hx,NormedSpace.normalize,real_inner_smul_left,hn,mul_zero]
  have hid : ⟪gapBaseGradient S w (γ r),deriv γ r⟫ = deriv (w ∘ γ) r := by
    rw [gapBaseGradient,gapTangentialGradient,inner_sub_left,real_inner_smul_left,hn',
      mul_zero,sub_zero,inner_gradientWithin_left,he.deriv]
  rw [← hid]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hv,mul_one])

end RemovableSingularityLean.OneSidedCurvature
