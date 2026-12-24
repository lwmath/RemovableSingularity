/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal

/-!
# The derivative of a scalar test along a tangential field

§3. The projected derivative is independent of the
choice of measurable unit normal.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

open OneSidedCurvature

theorem growth_direction {S : Set E3} {x n W : E3} {ζ : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hn : euclideanUnitNormal S x n)
    (ht : ⟪n,W⟫ = 0) (hζ : DifferentiableAt ℝ ζ x) :
    fderiv ℝ ζ x W = ⟪gapBaseGradient S ζ x,W⟫ := by
  obtain ⟨f,hf⟩ := hs x hx
  obtain ⟨_,hm,_,hr⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨hn,g,hg,hgo⟩ := hn
  have he : gapLocalNormal f x = n ∨ gapLocalNormal f x = -n := by
    have hf' : defines_surface_at 1 f S x := ⟨hf.1.of_le (by norm_num),hf.2⟩
    apply hg.normal_eq_or_eq_neg hf' hx (ν := n) (η := gapLocalNormal f x)
    · exact norm_tangentSpace_vectorSpace.trans hn
    · exact norm_tangentSpace_vectorSpace.trans hm
    · rw [mfderiv_eq_fderiv]
      exact hgo
    · rw [mfderiv_eq_fderiv]
      exact fun v => (hr v).mp
  have h : ⟪gapLocalNormal f x,W⟫ = 0 := by
    rcases he with h|h <;> simp [h,ht]
  rw [higher_gradient_local hs hx hf hζ,inner_sub_left,real_inner_smul_left,h,mul_zero,
    sub_zero,inner_gradient_left]

end RemovableSingularityLean.RemovalCriteria
