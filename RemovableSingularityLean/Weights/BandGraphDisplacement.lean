/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphLog
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder bound on the derivative of the normal displacement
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

private theorem tensor {γ L K : ℝ} {N : Plane → E3} {A : Plane → Plane →L[ℝ] ℝ}
    (ha : nhBound D γ L A) (hn : nhBound D γ K N) :
    nhBound D γ (2*L*K) (fun x => (A x).smulRight (N x)) := by
  constructor
  · intro x hx
    have hl := (norm_nonneg _).trans (ha.1 x hx)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul ((ha.1 x hx).trans (by linarith)) (hn.1 x hx) (norm_nonneg _) (by positivity)
  intro x hx y hy
  have hl := (norm_nonneg _).trans (ha.1 y hy)
  have he : (A x).smulRight (N x) - (A y).smulRight (N y) =
      (A x - A y).smulRight (N x) + (A y).smulRight (N x - N y) := by
    ext v : 1
    simp only [sub_apply,add_apply,ContinuousLinearMap.smulRight_apply,sub_smul,smul_sub,
      sub_add_sub_cancel]
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_smulRight_apply]
  exact (add_le_add (mul_le_mul (ha.2 x hx y hy) (hn.1 x hx) (norm_nonneg _) (by positivity))
    (mul_le_mul (ha.1 y hy) (hn.2 x hx y hy) (norm_nonneg _) hl)).trans_eq (by ring)

theorem band_graph_displacement {γ L K : ℝ} {N : Plane → E3}
    (hc : ∀ x ∈ D, DifferentiableAt ℝ H x) (hc' : ∀ x ∈ D, DifferentiableAt ℝ N x)
    (hh : nhBound D γ L H) (hd : nhBound D γ L (fderiv ℝ H))
    (hn : nhBound D γ K N) (hn' : nhBound D γ K (fderiv ℝ N)) :
    let F := H • N
    (∀ x ∈ D, DifferentiableAt ℝ F x) ∧ nhBound D γ (4*L*K) (fderiv ℝ F) := by
  intro F
  have hb := nh_add (nh_smul hh hn') (tensor hd hn)
  rw [show 2*L*K + 2*L*K = 4*L*K by ring] at hb
  have he (x) (hx : x ∈ D) := (hc x hx).hasFDerivAt.smul (hc' x hx).hasFDerivAt
  refine ⟨fun x hx => (he x hx).differentiableAt,?_,?_⟩
  · intro x hx
    unfold F
    rw [(he x hx).fderiv]
    exact hb.1 x hx
  intro x hx y hy
  unfold F
  rw [(he x hx).fderiv,(he y hy).fderiv]
  exact hb.2 x hx y hy


end RemovableSingularityLean.Weights
