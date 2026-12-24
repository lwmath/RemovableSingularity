/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusCut
public import RemovableSingularityLean.IntrinsicFlux.FluxRayRadius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Differentiation of the cutoff in a core

§5. The cutoff mixes the uncorrected and
corrected logarithms on a single branch. Its derivative acts
only on the difference of the logarithms.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

open InnerProductSpace

private theorem flux_cut_gradient_sum {S : Set E3} {x : E3} {s Z Y : E3 → ℝ}
    {a b : ℝ} (hs : embedded_surface S) (hx : x ∈ S)
    (hy : HasFDerivWithinAt Y
      (a • fderivWithin ℝ Z S x + b • fderivWithin ℝ s S x) S x) :
    gapBaseGradient S Y x = a • gapBaseGradient S Z x + b • gapBaseGradient S s x := by
  obtain ⟨g,hg,hN⟩ := exists_tangent_equation hs hx
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  let n := gapLocalNormal g x
  have ht (w : E3) : w ∈ tangentConeAt ℝ S x ↔ ⟪n,w⟫ = 0 := by
    rw [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp),SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hperp (f : E3 → ℝ) : ⟪n,gapBaseGradient S f x⟫ = 0 := by
    unfold n
    rw [gapBaseGradient,gapTangentialGradient,hN,NormedSpace.normalize_eq_self_of_norm_eq_one hn,
      inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,sub_self]
  let w := gapBaseGradient S Y x - (a • gapBaseGradient S Z x + b • gapBaseGradient S s x)
  have hor : ⟪n,w⟫ = 0 := by
    simp only [w,inner_sub_right,inner_add_right,real_inner_smul_right,hperp,mul_zero,
      add_zero,sub_zero]
  have he (f : E3 → ℝ) : ⟪gapBaseGradient S f x,w⟫ = fderivWithin ℝ f S x w := by
    rw [gapBaseGradient,gapTangentialGradient,hN,NormedSpace.normalize_eq_self_of_norm_eq_one hn,
      inner_sub_left,real_inner_smul_left,show ⟪gapLocalNormal g x,w⟫ = 0 from hor,
      mul_zero,sub_zero,inner_gradientWithin_left]
  suffices hh : ⟪w,w⟫ = 0 from sub_eq_zero.mp (inner_self_eq_zero.mp hh)
  have hD := hy.differentiableWithinAt.hasFDerivWithinAt.unique_on hy ((ht w).mpr hor)
  conv_lhs => lhs; unfold w
  rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,he,he,he,hD,
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,sub_self]

theorem flux_cut_gradient {S : Set E3} {x : E3} {s Z Y : E3 → ℝ} {l : ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hpos : 0 < s x)
    (hd : DifferentiableWithinAt ℝ s S x) (hZ : DifferentiableWithinAt ℝ Z S x)
    (he : ∀ᶠ y in 𝓝[S] x, Y y = Real.log (s y) +
      fluxRadiusCut ((s y - l)/l) * (Z y - Real.log (s y))) :
    let r := (s x - l)/l
    DifferentiableWithinAt ℝ Y S x ∧
      gapBaseGradient S Y x = fluxRadiusCut r • gapBaseGradient S Z x +
        ((1 - fluxRadiusCut r)/s x + deriv fluxRadiusCut r / l * (Z x - Real.log (s x))) •
          gapBaseGradient S s x := by
  intro r
  let P := fderivWithin ℝ s S x
  have hlog := hd.hasFDerivWithinAt.log hpos.ne'
  have hr : HasFDerivWithinAt (fun y => (s y - l)/l) (l⁻¹ • P) S x := by
    simpa only [div_eq_inv_mul] using (hd.hasFDerivWithinAt.sub_const l).const_mul (l⁻¹)
  have hc := (flux_radius_cut.1.differentiable (by simp) r).hasDerivAt.comp_hasFDerivWithinAt x hr
  have ht := (hlog.add (hc.mul (hZ.hasFDerivWithinAt.sub hlog))).congr_of_eventuallyEq
    he (he.self_of_nhdsWithin hx)
  refine ⟨ht.differentiableWithinAt,flux_cut_gradient_sum hs hx ?_⟩
  convert ht using 1
  ext w
  simp only [add_apply,smul_apply,sub_apply,smul_eq_mul,Function.comp_apply,Pi.sub_apply,P,r,div_eq_mul_inv]
  ring
end RemovableSingularityLean.IntrinsicFlux
