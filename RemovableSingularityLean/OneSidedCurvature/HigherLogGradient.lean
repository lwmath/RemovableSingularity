/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.NormNum

/-!
# Continuity of the vector entering the logarithmic test

§4. The flux pairs with the projected gradient itself. Identify
that vector using any continuous local normal. This also accounts for
the nonuniqueness of the differential relative to the surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry InnerProductSpace
open scoped RealInnerProductSpace ContDiff Manifold

variable {S : Set E3} {ζ f : E3 → ℝ} {x : E3}

theorem higher_gradient_local (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) (hz : DifferentiableAt ℝ ζ x) :
    let n := gapLocalNormal f x
    gapBaseGradient S ζ x = gradient ζ x - ⟪n, gradient ζ x⟫ • n := by
  intro n
  let g := (hs x hx).choose
  have hg : defines_surface_at 2 g S x := (hs x hx).choose_spec
  obtain ⟨_, hn, _, ho⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨_, hm, _, hr⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have he : gapLocalNormal g x = n ∨ gapLocalNormal g x = -n := by
    have hf' : defines_surface_at 1 f S x := ⟨hf.1.of_le (by norm_num), hf.2⟩
    have hg' : defines_surface_at 1 g S x := ⟨hg.1.of_le (by norm_num), hg.2⟩
    apply hf'.normal_eq_or_eq_neg hg' hx (ν := n) (η := gapLocalNormal g x)
    · exact norm_tangentSpace_vectorSpace.trans hn
    · exact norm_tangentSpace_vectorSpace.trans hm
    · rw [mfderiv_eq_fderiv]
      exact fun v => (ho v).mp
    · rw [mfderiv_eq_fderiv]
      exact fun v => (hr v).mp
  have hproj : gapBaseGradient S ζ x = gapTangentialGradient S n ζ x := by
    rw [gapBaseGradient, gapBaseNormal, dite_eq_left (hs x hx)]
    change gapTangentialGradient S (NormedSpace.normalize (gapLocalNormal g x)) ζ x = _
    rw [NormedSpace.normalize_eq_self_of_norm_eq_one hm]
    rcases he with h|h
    · rw [h]
    · rw [h, gapTangentialGradient_neg]
  rw [hproj, gapTangentialGradient]
  apply ext_inner_right ℝ
  intro v
  have ht : v - ⟪n,v⟫ • n ∈ tangentConeAt ℝ S x := by
    rw [gap_tangentConeAt_eq hx hf hn (fun z => (ho z).mp), SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]
  have hd := (hz.differentiableWithinAt (s := S)).hasFDerivWithinAt.unique_on
    hz.hasFDerivAt.hasFDerivWithinAt ht
  rw [← inner_gradientWithin_left, ← inner_gradient_left] at hd
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    mul_comm _ ⟪n,v⟫, mul_comm _ ⟪n,v⟫, ← real_inner_comm n (gradientWithin ζ S x),
    ← real_inner_comm n (gradient ζ x), ← real_inner_smul_right, ← real_inner_smul_right,
    ← inner_sub_right, ← inner_sub_right]
  exact hd

theorem higher_gradient_continuous (hs : embedded_surface S) (hz : ContDiff ℝ 1 ζ) :
    ContinuousOn (gapBaseGradient S ζ) S := by
  intro x hx
  obtain ⟨f, hf⟩ := hs x hx
  have hg : ContinuousWithinAt (gradient ζ) S x :=
    ((toDual ℝ E3).symm.continuous.comp (hz.continuous_fderiv one_ne_zero)).continuousWithinAt
  have hn : ContinuousWithinAt (gapLocalNormal f) S x :=
    (gap_local_normal_eventually hf).self_of_nhds.1.continuousAt.continuousWithinAt
  refine (hg.sub ((hn.inner (𝕜 := ℝ) hg).smul hn)).congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin,
    (gap_local_normal_eventually hf).filter_mono nhdsWithin_le_nhds] with y hy hfy
  exact higher_gradient_local hs hy hfy.2.2.1 (hz.differentiable one_ne_zero y)

end RemovableSingularityLean.OneSidedCurvature
