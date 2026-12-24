/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLift
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Derivatives of the equation of a rescaled wall graph

§4. The first derivative of the height in the vertical
direction is one. Differentiating the horizontal part of the
gradient introduces a single inverse scaling factor.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

theorem tube_wall_defining_jet {e q x : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {t : ℝ} {v : Plane → ℝ} (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (ht : 0 < t) :
    let R := fun z => t⁻¹ • i.toContinuousLinearMap.adjoint (z - q)
    let h := fun z => ⟪e,z - q⟫ - t * v (R z)
    ContDiffAt ℝ 2 v (R x) → ContDiffAt ℝ 2 h x ∧ 1 ≤ ‖gradient h x‖ ∧
      gradient h x = e - i (gradient v (R x)) ∧
      ∀ w : E3, D (gradient h) x w =
        -i ((toDual ℝ Plane).symm (D (D v) (R x) (t⁻¹ • i.toContinuousLinearMap.adjoint w))) := by
  intro R h hv
  let P := i.toContinuousLinearMap.adjoint
  have hr (z : E3) : HasFDerivAt R (t⁻¹ • P) z := by
    have hd := (P.hasFDerivAt.comp z (hasFDerivAt_sub_const q)).const_smul t⁻¹
    rw [ContinuousLinearMap.comp_id] at hd
    exact hd
  have hs : ContDiffAt ℝ 2 (fun z : E3 => z - q) x := contDiffAt_id.sub contDiffAt_const
  have hR : ContDiffAt ℝ 2 R x := (P.contDiff.contDiffAt.comp x hs).const_smul _
  have hh : ContDiffAt ℝ 2 h x :=
    ((innerSL ℝ e).contDiff.contDiffAt.comp x hs).sub (contDiffAt_const.mul (hv.comp x hR))
  have hg : gradient h =ᶠ[𝓝 x] fun z => e - i (gradient v (R z)) := by
    filter_upwards [hR.continuousAt.eventually (hv.eventually (by decide))] with z hz
    have hd := ((innerSL ℝ e).hasFDerivAt.comp z (hasFDerivAt_sub_const q)).sub
      (((hz.differentiableAt (by decide)).hasFDerivAt.comp z (hr z)).const_mul t)
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left,show D h z = _ from hd.fderiv]
    change ⟪e,w⟫ - t * D v (R z) (t⁻¹ • P w) =
      ⟪e - i.toContinuousLinearMap (gradient v (R z)),w⟫
    rw [inner_sub_left,← ContinuousLinearMap.adjoint_inner_right,inner_gradient_left,
      map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
  refine ⟨hh,?_,hg.eq_of_nhds,?_⟩
  · have hb := abs_real_inner_le_norm e (gradient h x)
    rwa [he,one_mul,hg.eq_of_nhds,inner_sub_right,real_inner_self_eq_norm_sq,he,
      (hi _).mpr ⟨_,rfl⟩,one_pow,sub_zero,abs_one,← hg.eq_of_nhds] at hb
  have hd := (hv.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hu := (toDual ℝ Plane).symm.toContinuousLinearMap.hasFDerivAt.comp (R x) hd.hasFDerivAt
  have hu' := (i.toContinuousLinearMap.hasFDerivAt.comp x (hu.comp x (hr x))).const_sub e
  rw [hg.fderiv_eq,show D (fun z => e - i (gradient v (R z))) x = _ from hu'.fderiv]
  exact fun _ => rfl

theorem tube_wall_curvature_jet {e q x : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {t : ℝ} {v : Plane → ℝ} (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (ht : 0 < t) :
    let R := fun z => t⁻¹ • i.toContinuousLinearMap.adjoint (z - q)
    let h := fun z => ⟪e,z - q⟫ - t * v (R z)
    ContDiffAt ℝ 2 v (R x) → ContDiffAt ℝ 2 h x ∧ 1 ≤ ‖gradient h x‖ ∧
      ‖D (gradient h) x‖ ≤ ‖D (D v) (R x)‖ / t := by
  intro R h hv
  obtain ⟨hc,hn,_,hd⟩ := tube_wall_defining_jet (q := q) (x := x) (v := v) he hi ht hv
  let P := i.toContinuousLinearMap.adjoint
  refine ⟨hc,hn,?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  change ‖D (gradient h) x w‖ ≤ _
  rw [show D (gradient h) x w = _ from hd w]
  rw [norm_neg,i.norm_map,LinearIsometryEquiv.norm_map]
  have hw : ‖P w‖ ≤ ‖w‖ := by
    simpa using (white_projection_lipschitz i).dist_le_mul w 0
  refine ((D (D v) (R x)).le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),div_eq_mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) (norm_nonneg _)

end RemovableSingularityLean.OneSidedCurvature
