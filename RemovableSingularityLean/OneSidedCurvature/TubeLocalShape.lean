/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.NormNum

/-!
# Local orientation of the normal and shape operator

§4. Fix a regular local equation to compute a continuous
normal and its projected differential. The pointwise base choice agrees
with this pair up to one common sign.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry NormedSpace
open scoped RealInnerProductSpace ContDiff

variable {S : Set E3} {x : E3} {g : E3 → ℝ}

private theorem tube_local_normal_data (hg : defines_surface_at 2 g S x) :
    ∀ᶠ y in 𝓝[S] x, ‖gapLocalNormal g y‖ = 1 ∧ ∃ f, defines_surface_at 1 f S y ∧
      ∀ v, fderiv ℝ f y v = 0 → ⟪gapLocalNormal g y,v⟫ = 0 := by
  filter_upwards [(gap_local_normal_eventually hg).filter_mono nhdsWithin_le_nhds] with y hy
  obtain ⟨_,hn,hf,ho⟩ := hy
  exact ⟨hn,g,⟨hf.1.of_le (by norm_num),hf.2⟩,fun v => (ho v).mp⟩

private theorem tube_shape_eq_of_agree {d : E3 → E3} (hx : x ∈ S)
    (hg : defines_surface_at 2 g S x) (he : d =ᶠ[𝓝[S] x] gapLocalNormal g) :
    let n := gapLocalNormal g
    gapTangentialShape S d x = (fderiv ℝ n x).comp
      (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (n x)).smulRight (n x)) := by
  intro n
  obtain ⟨hc,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have he' : (fun y => normalize (d y)) =ᶠ[𝓝[S] x] n := by
    filter_upwards [he, tube_local_normal_data hg] with y hy hy'
    rw [hy, normalize_eq_self_of_norm_eq_one hy'.1]
  have hnx : normalize (d x) = n x := he'.self_of_nhdsWithin hx
  have hd : DifferentiableAt ℝ n x := hc.differentiableAt one_ne_zero
  apply ContinuousLinearMap.ext
  intro v
  have ht : v - ⟪n x,v⟫ • n x ∈ tangentConeAt ℝ S x := by
    rw [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp), SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]
  rw [gapTangentialShape_apply, hnx, he'.fderivWithin_eq_of_mem hx]
  exact (hd.differentiableWithinAt (s := S)).hasFDerivWithinAt.unique_on
    hd.hasFDerivAt.hasFDerivWithinAt ht

/-- On each surface chart the base normal and shape agree with the
regular local pair or with its simultaneous negative. -/
theorem tube_local_shape (hs : embedded_surface S) (hx : x ∈ S)
    (hg : defines_surface_at 2 g S x) :
    let n := gapLocalNormal g
    let A := (fderiv ℝ n x).comp
      (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (n x)).smulRight (n x))
    (gapBaseNormal S x x = n x ∧ gapTangentialShape S (gapBaseNormal S x) x = A) ∨
      (gapBaseNormal S x x = -n x ∧ gapTangentialShape S (gapBaseNormal S x) x = -A) := by
  intro n A
  let d := gapBaseNormal S x
  have hf := (hs x hx).choose_spec
  obtain ⟨hc,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have he : d =ᶠ[𝓝[S] x] n ∨ d =ᶠ[𝓝[S] x] -n := by
    unfold d
    rw [gapBaseNormal, dite_eq_left (hs x hx)]
    exact gap_normal_eventuallyEq_or_neg hx
      (gap_local_normal_eventually hf).self_of_nhds.1.continuousAt.continuousWithinAt
      hc.continuousAt.continuousWithinAt (tube_local_normal_data hf) (tube_local_normal_data hg)
  rcases he with h|h
  · exact Or.inl ⟨h.self_of_nhdsWithin hx, tube_shape_eq_of_agree hx hg h⟩
  refine Or.inr ⟨h.self_of_nhdsWithin hx, ?_⟩
  have hshape : gapTangentialShape S n x = A := tube_shape_eq_of_agree hx hg .rfl
  rw [← hshape]
  refine gapTangentialShape_eq_neg hx hg ?_ ?_ ?_
  · rwa [normalize_eq_self_of_norm_eq_one hn]
  · rw [normalize_eq_self_of_norm_eq_one hn]
    exact fun v => (ho v).mp
  filter_upwards [h] with y hy
  simp only [Function.comp_apply, show gapBaseNormal S x y = -n y from hy, Pi.neg_apply,
    normalize_neg]

end RemovableSingularityLean.OneSidedCurvature
