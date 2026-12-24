/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphLog
public import RemovableSingularityLean.Weights.BandFoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder change of a graph differential composed with the projected coordinate
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

open NormedSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

variable {S : Set E3} {c x e : E3} {j : Plane →ₗᵢ[ℝ] E3}
  {u v H : Plane → ℝ} {b : ℝ} {z : Plane}

local notation "Op" => E3 →L[ℝ] E3

theorem band_graph_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Plane → Plane →L[ℝ] F} {γ K ℓ : ℝ} {P Q : Op} {w : Plane}
    (j : Plane →ₗᵢ[ℝ] E3) (ha : nhBound D γ K A) (hz : z ∈ D) (hw : w ∈ D)
    (hγ : γ ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ) (hu : ℓ ≤ 1) (hzw : dist z w ≤ 16384*ℓ)
    (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) (hd : ‖P-Q‖ ≤ 4*ℓ) :
    let R := j.toContinuousLinearMap.adjoint
    ‖(A w).comp (R.comp Q)‖ ≤ K ∧
    ‖(A z).comp (R.comp P) - (A w).comp (R.comp Q)‖ ≤ K * (16384^γ + 4) * ℓ^γ := by
  intro R
  have hK := (norm_nonneg _).trans (ha.1 w hw)
  have hr : ‖R‖ ≤ 1 := by
    unfold R
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact j.norm_toContinuousLinearMap_le
  have hb (B : Plane →L[ℝ] F) (T : Op) :
      ‖B.comp (R.comp T)‖ ≤ ‖B‖ * ‖T‖ :=
    (B.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ((R.opNorm_comp_le T).trans
      (mul_le_of_le_one_left (norm_nonneg _) hr)) (norm_nonneg _))
  refine ⟨(hb _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hq).trans (ha.1 _ hw)),?_⟩
  have he : (A z).comp (R.comp P) - (A w).comp (R.comp Q) =
      (A z - A w).comp (R.comp P) + (A w).comp (R.comp (P-Q)) := by
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub R,
      ContinuousLinearMap.comp_sub,sub_add_sub_cancel]
  have hl : ℓ ≤ ℓ^γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hℓ hu hγ.2.le
  rw [he]
  refine ((norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))).trans ?_
  have h₁ := (ha.2 _ hz _ hw).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hzw hγ.1.le) hK)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16384) hℓ.le] at h₁
  exact (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hp).trans h₁)
    (mul_le_mul (ha.1 _ hw) (hd.trans (mul_le_mul_of_nonneg_left hl
      (by norm_num : (0:ℝ) ≤ 4))) (norm_nonneg _) hK)).trans_eq (by ring)


end RemovableSingularityLean.Weights
