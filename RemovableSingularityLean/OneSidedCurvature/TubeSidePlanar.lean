/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLift
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.NormNum

/-!
# Planar reference data for the disk tube

§4. Extend the reference function by orthogonal
projection. The first and second derivative bounds on the disk
are unchanged and the zero set is exactly the parametrized graph.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology
open scoped RealInnerProductSpace

open RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_side_planar {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {e : E3} {u : Plane → ℝ}
    {s A L : ℝ} (hA : 0 < A) (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hu : ∀ z ∈ ball p s, ContDiffAt ℝ 2 u z)
    (hd : ∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ 1)
    (hm : ∀ z ∈ ball p s, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ L) :
    let P := i.toContinuousLinearMap.adjoint
    let w := u ∘ P
    let h := fun x => ⟪e,x⟫ - u (P x)
    let U := {x : E3 | P x ∈ ball p s ∧ |h x| < A}
    graphHeight e w = h ∧
    {x ∈ U | h x = 0} = (fun z => i z + u z • e) '' ball p s ∧
    (∀ z ∈ ball p s, ContDiffAt ℝ 2 w (i z)) ∧
    (∀ z ∈ ball p s, ‖fderiv ℝ w (i z)‖ ≤ 1) ∧
    (∀ z ∈ ball p s, ‖fderiv ℝ (fderiv ℝ w) (i z)‖ ≤ L) := by
  intro P w h U
  have hpi (z) : P (i z) = z := DFunLike.congr_fun i.adjoint_comp_self z
  have hpe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,map_zero,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self]
  have hP : ‖P‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map _).le.trans
    i.norm_toContinuousLinearMap_le
  have hc (z) (hz : z ∈ ball p s) : ContDiffAt ℝ 2 u (P (i z)) := by rw [hpi]; exact hu z hz
  refine ⟨?_,?_,fun z hz => (hc z hz).comp (i z) P.contDiff.contDiffAt,?_,?_⟩
  · funext x
    unfold graphHeight w h
    rw [Function.comp_apply,map_sub,map_smul,hpe,smul_zero,sub_zero]
  · ext x
    constructor
    · rintro ⟨⟨hx,_⟩,hx'⟩
      have hh : ⟪e,x⟫ = u (P x) := sub_eq_zero.mp hx'
      refine ⟨P x,hx,?_⟩
      change i (P x) + u (P x) • e = x
      rw [show i (P x) = _ from white_projection_split he hi x,← hh,sub_add_cancel]
    · rintro ⟨z,hz,rfl⟩
      have hp : P (i z + u z • e) = z := by rw [map_add,map_smul,hpe,smul_zero,add_zero,hpi]
      have hh : h (i z + u z • e) = 0 := by
        unfold h
        rw [hp,inner_add_right,(hi _).mpr ⟨z,rfl⟩,real_inner_smul_right,
          real_inner_self_eq_norm_sq,he,one_pow,mul_one,zero_add,sub_self]
      exact ⟨⟨hp.symm ▸ hz,by rw [hh,abs_zero]; exact hA⟩,hh⟩
  · intro z hz
    unfold w
    rw [(((hc z hz).differentiableAt (by norm_num)).hasFDerivAt.comp (i z) P.hasFDerivAt).fderiv,hpi]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hP).trans (hd z hz))
  · intro z hz
    have H := hc z hz
    have heq : fderiv ℝ w =ᶠ[𝓝 (i z)] fun x => (fderiv ℝ u (P x)).comp P := by
      filter_upwards [P.continuous.continuousAt.eventually (H.eventually (by norm_num))] with x hx
      exact ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp x P.hasFDerivAt).fderiv
    have h₁ := ((H.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.comp (i z) P.hasFDerivAt
    have h₂ := h₁.clm_comp (hasFDerivAt_const P (i z))
    have hj (x) : ‖P x‖ ≤ ‖x‖ := by simpa only [one_mul] using P.le_of_opNorm_le hP x
    refine ContinuousLinearMap.opNorm_le_bound₂ _ ((norm_nonneg (fderiv ℝ (fderiv ℝ u) z)).trans (hm z hz)) ?_
    intro x y
    rw [heq.fderiv_eq]
    erw [h₂.fderiv]
    simp only [add_apply,ContinuousLinearMap.comp_apply,
      zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply,hpi]
    exact (fderiv ℝ (fderiv ℝ u) z).le_of_opNorm₂_le_of_le (hm z hz) (hj x) (hj y)

end RemovableSingularityLean.OneSidedCurvature
