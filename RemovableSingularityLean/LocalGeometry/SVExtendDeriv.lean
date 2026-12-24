/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLipBase
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Tangent derivative of a normal velocity

§2. Differentiate on the patch and resolve tangent
directions in the reciprocal frame. No derivative in the normal
direction of the extension enters the formula.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- The tangent differential is fixed by the normal velocity on the
patch, independently of the chosen ambient extension. -/
theorem sv_extend_deriv {X N : Plane → E3} {u : Plane → ℝ} {Y : E3 → E3} {x : Plane}
    {A : E3 →L[ℝ] E3}
    (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    (hu : ContDiff ℝ 1 u) (hY : ContDiff ℝ 1 Y)
    (he : ∀ᶠ y in 𝓝 x, Y (X y) = u y • N y) :
    ⟪N x, svGrad X u x⟫ = 0 ∧ ∀ v, ⟪N x, v⟫ = 0 →
      D Y (X x) v = u x • A v + ⟪svGrad X u x, v⟫ • N x := by
  obtain ⟨_, hy, hd⟩ := jo_dual hc hi ht
  have he' : Y ∘ X =ᶠ[𝓝 x] fun y => u y • N y := he
  have hf := he'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hY.differentiable one_ne_zero _) (hc.differentiableAt (by decide)),
    fderiv_fun_smul (hu.differentiable one_ne_zero _) (hN.differentiableAt one_ne_zero)] at hf
  have h (i) : D Y (X x) (D X x (b i)) =
      u x • A (D X x (b i)) + ⟪svGrad X u x, D X x (b i)⟫ • N x := by
    have h' := DFunLike.congr_fun hf (b i)
    simp only [comp_apply, add_apply, smul_apply, smulRight_apply] at h'
    simp only [h', svGrad, sum_inner, real_inner_smul_left, hd, hT, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  constructor
  · simp only [svGrad, inner_sum, real_inner_smul_right, hy, mul_zero, Finset.sum_const_zero]
  · intro v hv
    have hex := jo_dual_expand hn ht hy hd v
    rw [hv, zero_smul, sub_zero] at hex
    rw [← hex]
    simp only [map_sum, map_smul, h, inner_sum, real_inner_smul_right, smul_add,
      Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)

end RemovableSingularityLean.LocalGeometry
