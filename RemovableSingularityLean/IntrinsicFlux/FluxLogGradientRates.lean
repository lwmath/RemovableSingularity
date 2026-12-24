/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
public import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The gradient of the corrected logarithm in a cell

§5. Use the local expression only on the surface.
Its intrinsic gradient is independent of the ambient extension.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature InnerProductSpace
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_log_gradient_rates {S : Set E3} {x e : E3} {g u B Z : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (hu : DifferentiableAt ℝ u x) (hpos : 0 < u x) (hgrad : gapBaseGradient S u x = e)
    (he : ‖e‖ = 1) (ho : ⟪gapLocalNormal g x,e⟫ = 0)
    (hb : DifferentiableAt ℝ B x) (hz : ∀ᶠ y in 𝓝[S] x, Z y = Real.log (u y) + B y) :
    let n := gapLocalNormal g x
    let v := tubeCross n e
    let R := gapBaseGradient S Z x
    DifferentiableWithinAt ℝ Z S x ∧ ⟪n,R⟫ = 0 ∧
      ⟪R,e⟫ - 1 / u x = D B x e ∧ ⟪R,v⟫ = D B x v := by
  intro n v R
  let Y := fun y => Real.log (u y) + B y
  have h : Z =ᶠ[𝓝[S] x] Y := hz
  have hY : DifferentiableAt ℝ Y x := (hu.log hpos.ne').add hb
  have hR : R = gapBaseGradient S Y x := by
    simp only [R,gapBaseGradient,gapTangentialGradient,gradientWithin,h.fderivWithin_eq_of_mem hx]
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  obtain ⟨hor,ht⟩ := flux_oriented_frame hn he ho
  have hv : ⟪n,v⟫ = 0 := ht 1
  have hev : ⟪e,v⟫ = 0 := (orthonormal_iff_ite.mp hor 0 1).trans (ite_eq_right zero_ne_one)
  have hw (w : E3) (htan : ⟪n,w⟫ = 0) : ⟪R,w⟫ = (u x)⁻¹ * ⟪e,w⟫ + D B x w := by
    rw [hR,higher_gradient_local hs hx hg hY,← hgrad,higher_gradient_local hs hx hg hu]
    simp only [inner_sub_left,real_inner_smul_left,show ⟪gapLocalNormal g x,w⟫ = 0 from htan,
      mul_zero,sub_zero,inner_gradient_left]
    unfold Y
    rw [fderiv_fun_add (hu.log hpos.ne') hb,fderiv.log hu hpos.ne',add_apply,smul_apply,smul_eq_mul]
  refine ⟨hY.differentiableWithinAt.congr_of_eventuallyEq_of_mem h hx,?_,?_,?_⟩
  · rw [hR,higher_gradient_local hs hx hg hY]
    change ⟪n,gradient Y x - ⟪n,gradient Y x⟫ • n⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,sub_self]
  · rw [hw e ho,real_inner_self_eq_norm_sq,he,one_pow,mul_one,one_div,add_sub_cancel_left]
  · rw [hw v hv,hev,mul_zero,zero_add]
end RemovableSingularityLean.IntrinsicFlux
