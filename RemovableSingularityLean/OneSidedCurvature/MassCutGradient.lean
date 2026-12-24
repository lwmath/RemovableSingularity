/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
import RemovableSingularityLean.FiniteGenus.NormalCharts
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.NormNum

/-!
# Restricting an ambient cutoff to the surface

§4. The relative differential need only agree with the
ambient one on tangent directions. Test both on the projected gradient
itself to keep the bound independent of the surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry FiniteGenus
open scoped RealInnerProductSpace

/-- The surface gradient of an ambient cutoff is bounded by the ambient operator norm. -/
theorem mass_cut_gradient {S : Set E3} {w : E3 → ℝ} {x : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hw : DifferentiableAt ℝ w x) :
    ‖gapBaseGradient S w x‖ ≤ ‖fderiv ℝ w x‖ := by
  have hf := (hs x hx).choose_spec
  obtain ⟨_, hn, _, hker⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨φ, hφ⟩ := normal_chart_of_equation hx hf hn hker
  rw [gapBaseGradient, gapBaseNormal, dite_eq_left (hs x hx),
    NormedSpace.normalize_eq_self_of_norm_eq_one hn]
  let n := gapLocalNormal (hs x hx).choose x
  let v := gapTangentialGradient S n w x
  have hv : ⟪n, v⟫ = 0 := by
    rw [show v = gradientWithin w S x - ⟪n, gradientWithin w S x⟫ • n from rfl,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖n‖ = 1 from hn, one_pow, mul_one, sub_self]
  have he : fderivWithin ℝ w S x v = fderiv ℝ w x v := by
    obtain ⟨a, ha⟩ := (hφ.tangent hf v).mp ((hker v).mpr hv)
    have hd := (hφ.2.2.1.differentiableAt (by norm_num)).hasFDerivAt
    have h₁ := (hw.differentiableWithinAt (s := S)).hasFDerivWithinAt.comp_hasFDerivAt_of_eq
      0 hd hφ.2.2.2.1 hφ.2.1.symm
    have h₂ := hw.hasFDerivAt.hasFDerivWithinAt.comp_hasFDerivAt_of_eq
      0 hd hφ.2.2.2.1 hφ.2.1.symm
    rw [← ha]
    exact DFunLike.congr_fun (h₁.unique h₂) a
  have hsq : ‖v‖ ^ 2 = fderiv ℝ w x v := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪gradientWithin w S x - ⟪n, gradientWithin w S x⟫ • n, v⟫ = _
    rw [inner_sub_left, real_inner_smul_left, hv, mul_zero, sub_zero, inner_gradientWithin_left, he]
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with hz | hp
  · exact hz.ge.trans (norm_nonneg _)
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← sq, hsq]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((fderiv ℝ w x).le_opNorm v))

end RemovableSingularityLean.OneSidedCurvature
