/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxGradient
import RemovableSingularityLean.IntrinsicFlux.FluxTraceFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Surface divergence in the polar frame

§5. Use ambient differentiable extensions only on the tangent
plane. Require a realizing frame and extension, and the same trace in
every tangent orthonormal frame for every such extension.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff
local notation "Q" => ℝ × ℝ

@[expose] def fluxHasDiv (S : Set E3) (e : E3 → E3) (x : E3) (a : ℝ) : Prop :=
  x ∈ S ∧ (∃ Y : E3 → E3, DifferentiableAt ℝ Y x ∧ Y =ᶠ[𝓝[S] x] e) ∧
  (∃ b : Fin 2 → E3, Orthonormal ℝ b ∧ ∀ i, b i ∈ tangentConeAt ℝ S x) ∧
  ∀ Y : E3 → E3, DifferentiableAt ℝ Y x → Y =ᶠ[𝓝[S] x] e →
    ∀ b : Fin 2 → E3, Orthonormal ℝ b → (∀ i, b i ∈ tangentConeAt ℝ S x) →
      (∑ i, ⟪fderiv ℝ Y x (b i), b i⟫) = a

theorem flux_polar_trace {S : Set E3} {x V W : E3} {Y e : E3 → E3} {j m : ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hj : 0 < j)
    (ht : V ∈ tangentConeAt ℝ S x) (hu : W ∈ tangentConeAt ℝ S x)
    (hv : ⟪V,V⟫ = 1) (hw : ⟪W,W⟫ = j ^ 2) (ho : ⟪V,W⟫ = 0)
    (hY : DifferentiableAt ℝ Y x) (he : Y =ᶠ[𝓝[S] x] e)
    (hr : ⟪fderiv ℝ Y x V,V⟫ = 0) (ha : ⟪fderiv ℝ Y x W,W⟫ = m * j) :
    fluxHasDiv S e x (m / j) := by
  let w := j⁻¹ • W
  let b : Fin 2 → E3 := ![V,w]
  have hw' : ⟪w,w⟫ = 1 := by
    unfold w
    rw [real_inner_smul_left,real_inner_smul_right,hw]
    field_simp
  have ho' : ⟪V,w⟫ = 0 := by
    unfold w
    rw [real_inner_smul_right,ho,mul_zero]
  have ho'' : ⟪w,V⟫ = 0 := (real_inner_comm _ _).trans ho'
  have hb : Orthonormal ℝ b := by
    refine orthonormal_iff_ite.mpr fun i k => ?_
    fin_cases i <;> fin_cases k
    · exact hv
    · exact ho'
    · exact ho''
    · exact hw'
  have ht' : w ∈ tangentConeAt ℝ S x := by
    obtain ⟨g,hg⟩ := hs x hx
    obtain ⟨_,hn,_,hp⟩ := (gap_local_normal_eventually hg).self_of_nhds
    rw [gap_tangentConeAt_eq hx hg hn (fun z => (hp z).mp), SetLike.mem_coe] at hu ⊢
    exact Submodule.smul_mem _ _ hu
  have hbt : ∀ i, b i ∈ tangentConeAt ℝ S x := by
    intro i
    fin_cases i
    · exact ht
    · exact ht'
  refine ⟨hx,⟨Y,hY,he⟩,⟨b,hb,hbt⟩,?_⟩
  intro Z hZ hz c hc hct
  have hz' : HasFDerivWithinAt Z (fderiv ℝ Y x) S x :=
    hY.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      (hz.trans he.symm) ((hz.trans he.symm).self_of_nhdsWithin hx)
  rw [flux_trace_frame hs hx hc hct hb hbt,Fin.sum_univ_two,
    hZ.hasFDerivAt.hasFDerivWithinAt.unique_on hz' (hbt 0),
    hZ.hasFDerivAt.hasFDerivWithinAt.unique_on hz' (hbt 1)]
  change ⟪fderiv ℝ Y x V,V⟫ + ⟪fderiv ℝ Y x (j⁻¹ • W),j⁻¹ • W⟫ = m / j
  rw [hr,zero_add,map_smul,real_inner_smul_left,real_inner_smul_right,ha]
  field_simp

end RemovableSingularityLean.IntrinsicFlux
