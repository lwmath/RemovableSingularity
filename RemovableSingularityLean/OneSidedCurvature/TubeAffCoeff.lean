/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLipBase
public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Moving coefficients from the vertically extended graph normal

§4. The ambient coefficient is constant on vertical lines,
as is its gradient. Its derivative contains two terms controlled by the
derivative of the unit normal. In each immersed chart, the coordinate
gradient is the orthogonal projection of the same ambient gradient.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem tube_aff_sv_grad {X : Plane → E3} {x : Plane} {n : E3} {c : E3 → ℝ}
    (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x)) (hn : ‖n‖ = 1)
    (ht : ∀ i, ⟪n,D X x (b i)⟫ = 0) (hd : DifferentiableAt ℝ c (X x)) :
    svGrad X (c ∘ X) x = svProj n (gradient c (X x)) := by
  obtain ⟨_,hy,hdual⟩ := jo_dual hc hi ht
  have hj (i j) : ⟪D X x (b i),joDual X j x⟫ = if i = j then 1 else 0 := by
    rw [real_inner_comm,hdual]
    by_cases h : i = j <;> simp [h,eq_comm]
  refine Eq.trans ?_ (jo_dual_expand hn hy ht hj (gradient c (X x)))
  rw [svGrad,fderiv_comp x hd (hc.differentiableAt (by decide))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply,real_inner_comm,inner_gradient_left]

theorem tube_aff_coeff_bound {N : E3 → E3} {x a t : E3} {M : ℝ}
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1) (hm : ‖D N x‖ ≤ M)
    (ha : ‖a‖ = 1) (ht : ‖t‖ = 1) :
    let c := fun y => ⟪a,svProj (N y) t⟫
    ContDiffAt ℝ 1 c x ∧ |c x| ≤ 1 ∧ ‖gradient c x‖ ≤ 2 * M := by
  intro c
  refine ⟨contDiffAt_const.inner ℝ (contDiffAt_const.sub
    ((hN.inner ℝ contDiffAt_const).smul hN)),?_,?_⟩
  · exact (abs_real_inner_le_norm a (svProj (N x) t)).trans
      (by rw [ha,one_mul]; exact (tube_proj_le hn t).trans_eq ht)
  let f := fun v y => ⟪v,N y⟫
  let L := fun v => (innerSL ℝ v).comp (D N x)
  have he : c = fun y => ⟪a,t⟫ - (f t * f a) y := by
    funext y
    change ⟪a,t - ⟪N y,t⟫ • N y⟫ = _
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm t (N y)]
    rfl
  have hd (v) : HasFDerivAt (f v) (L v) x :=
    (innerSL ℝ v).hasFDerivAt.comp x (hN.differentiableAt one_ne_zero).hasFDerivAt
  have hb (v w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ‖f v x • L w‖ ≤ M := by
    have h₁ : |f v x| ≤ 1 := by simpa only [hv,hn,mul_one] using abs_real_inner_le_norm v (N x)
    have h₂ : ‖L w‖ ≤ M := by
      refine ((innerSL ℝ w).opNorm_comp_le (D N x)).trans ?_
      rwa [innerSL_apply_norm,hw,one_mul]
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₂
  rw [gradient,LinearIsometryEquiv.norm_map,he,
    (((hd t).mul (hd a)).const_sub ⟪a,t⟫).fderiv,norm_neg,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb t a ht ha) (hb a t ha ht))

theorem tube_aff_coeff_vertical {e : E3} (he : ‖e‖ = 1) (w : E3 → ℝ) (a t x : E3) :
    let c := fun y => ⟪a,svProj (leafNormal (graphHeight e w) y) t⟫
    ∀ s : ℝ, c (x + s • e) = c x ∧ gradient c (x + s • e) = gradient c x := by
  intro c s
  have hv (y : E3) : c (y + s • e) = c y := by
    have hg : gradient (graphHeight e w) (y + s • e) = gradient (graphHeight e w) y := by
      rw [gradient,gradient,← fderiv_comp_add_right,
        show (fun z => graphHeight e w (z + s • e)) = fun z => graphHeight e w z + s from
          funext (fun z => graphHeight_translate he w z s),fderiv_add_const]
    unfold c leafNormal
    rw [hg]
  refine ⟨hv x,?_⟩
  rw [gradient,gradient,← fderiv_comp_add_right,show (fun y => c (y + s • e)) = c from funext hv]

theorem tube_aff_coeff {U : Set E3} {e : E3} {w : E3 → ℝ} {M : ℝ} (he : ‖e‖ = 1)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e))
    (hl : ∀ x ∈ U, ‖D w (x - ⟪e,x⟫ • e)‖ ≤ 1)
    (hm : ∀ x ∈ U, ‖D (D w) (x - ⟪e,x⟫ • e)‖ ≤ M)
    {x a t : E3} (hx : x ∈ U) (ha : ‖a‖ = 1) (ht : ‖t‖ = 1) :
    let c := fun y => ⟪a,svProj (leafNormal (graphHeight e w) y) t⟫
    ContDiffAt ℝ 1 c x ∧ |c x| ≤ 1 ∧ ‖gradient c x‖ ≤ 2 * M ∧
      ∀ s : ℝ, c (x + s • e) = c x ∧ gradient c (x + s • e) = gradient c x := by
  let h := graphHeight e w
  let N := leafNormal h
  obtain ⟨hc,hg,hD,_⟩ := tube_height_jet he hw hl hm hx
  have hp : gradient h x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hg.1)
  have hn : ‖N x‖ = 1 := NormedSpace.norm_normalize hp
  have hN : ContDiffAt ℝ 1 N x := by
    have hd := jo_grad_contdiff hc
    exact ((hd.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul hd
  have hM : ‖D N x‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hD) fun v => ?_
    have hq : ‖gradient h x‖ • D N x v = svProj (N x) (D (gradient h) x v) :=
      (tube_shape_formula hc hp).2.2 v
    calc
      _ ≤ ‖gradient h x‖ * ‖D N x v‖ := le_mul_of_one_le_left (norm_nonneg _) hg.1
      _ = ‖svProj (N x) (D (gradient h) x v)‖ := by
        rw [← hq,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ _ := (tube_proj_le hn _).trans ((D (gradient h) x).le_of_opNorm_le hD v)
  obtain ⟨h₁,h₂,h₃⟩ := tube_aff_coeff_bound hN hn hM ha ht
  exact ⟨h₁,h₂,h₃,tube_aff_coeff_vertical he w a t x⟩

end RemovableSingularityLean.OneSidedCurvature
