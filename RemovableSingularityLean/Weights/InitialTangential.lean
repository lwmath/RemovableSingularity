/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialLift
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import Mathlib.Tactic.Linarith

/-!
# Estimating the derivative of the radius in a normal chart

§6. The surface gradient is tangent and pairs with every
chart vector by the derivative of the pullback. The differential
of the chart is isometric at its center.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature FiniteGenus
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem initial_tangential {S : Set E3} {x : E3} {d : E3 → ℝ} {C : ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hC : 0 ≤ C)
    (h : ∀ (n : E3) (φ : Plane → E3), normal_chart S x n φ →
      ‖fderiv ℝ (d ∘ φ) 0‖ ≤ C) :
    ‖gapBaseGradient S d x‖ ≤ C := by
  let f := (hs x hx).choose
  have hf : defines_surface_at 2 f S x := (hs x hx).choose_spec
  let n := gapLocalNormal f x
  obtain ⟨_, hn, _, ho⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨φ,hφ⟩ := normal_chart_of_equation hx hf hn ho
  have hbound := h n φ hφ
  obtain ⟨_,h0,hc,hm,_,⟨i,hi,hr⟩,_⟩ := hφ
  have he : gapBaseGradient S d x = gradientWithin d S x - ⟪n,gradientWithin d S x⟫ • n := by
    rw [gapBaseGradient, gapBaseNormal, dite_eq_left (hs x hx)]
    change gapTangentialGradient S (NormedSpace.normalize n) d x = _
    rw [NormedSpace.normalize_eq_self_of_norm_eq_one hn,gapTangentialGradient]
  let g := gapBaseGradient S d x
  have hng : ⟪n,g⟫ = 0 := by
    unfold g
    rw [he,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      show ‖n‖ = 1 from hn,one_pow,mul_one,sub_self]
  obtain ⟨v,hv⟩ := (hr g).mp hng
  by_cases hd : DifferentiableWithinAt ℝ d S x
  · have hh : HasFDerivWithinAt d (fderivWithin ℝ d S x) S (φ 0) := by
      rw [h0]
      exact hd.hasFDerivWithinAt
    have hh' := hh.comp_hasFDerivAt 0 (hc.differentiableAt (by norm_num)).hasFDerivAt hm
    have hval : fderiv ℝ (d ∘ φ) 0 v = ‖g‖ ^ 2 := by
      rw [hh'.fderiv, ContinuousLinearMap.comp_apply,hi,hv,← inner_gradientWithin_left]
      have hgg := real_inner_self_eq_norm_sq g
      calc
        _ = ⟪g,g⟫ := by
          conv_rhs => lhs; rw [show g = _ from he]
          rw [inner_sub_left,real_inner_smul_left,hng,mul_zero,sub_zero]
        _ = _ := hgg
    have H := (fderiv ℝ (d ∘ φ) 0).le_of_opNorm_le hbound v
    rw [hval,Real.norm_of_nonneg (sq_nonneg _),← i.norm_map v,hv] at H
    change ‖g‖ ≤ C
    nlinarith only [H,hC,norm_nonneg g]
  · rw [he,gradientWithin,fderivWithin_zero_of_not_differentiableWithinAt hd]
    simpa using hC

end RemovableSingularityLean.Weights
